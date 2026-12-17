#import <UIKit/UIKit.h>
#import <mach/mach.h>
#import <os/proc.h>
#import <sys/utsname.h>

extern int device_case(const char *, const char *, size_t, double *);

// Each case gets a fresh process. Read the kernel high-water mark before the
// verifier can raise it, including peaks between user-space observations.
static int64_t peakThroughProof;
static NSDictionary *series;
void benchmark_details(const char *json) {
  NSData *data = [NSData dataWithBytes:json length:strlen(json)];
  series = [NSJSONSerialization JSONObjectWithData:data options:0 error:nil];
}
int benchmark_thermal(void) { return (int)NSProcessInfo.processInfo.thermalState; }
int64_t benchmark_peak(void) {
  task_vm_info_data_t vm;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&vm, &count) ==
          KERN_SUCCESS && count >= TASK_VM_INFO_REV3_COUNT)
    return vm.ledger_phys_footprint_peak;
  return -1;
}
// The lifetime peak cannot be reset after key compilation. Sample the
// live footprint just during the first proof as a separate lower bound.
static dispatch_queue_t samplerQueue;
static dispatch_source_t sampler;
static int64_t sampled;
static void sampleFootprint(void) {
  task_vm_info_data_t vm;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&vm, &count) ==
          KERN_SUCCESS && count >= TASK_VM_INFO_REV1_COUNT)
    sampled = MAX(sampled, (int64_t)vm.phys_footprint);
}
void benchmark_sampling_start(void) {
  samplerQueue = dispatch_queue_create("proof.footprint", DISPATCH_QUEUE_SERIAL);
  sampler = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, samplerQueue);
  sampleFootprint();
  dispatch_source_set_timer(sampler, DISPATCH_TIME_NOW, 2 * NSEC_PER_MSEC, 0);
  dispatch_source_set_event_handler(sampler, ^{ sampleFootprint(); });
  dispatch_resume(sampler);
}
int64_t benchmark_sampling_end(void) {
  dispatch_source_cancel(sampler);
  __block int64_t result;
  dispatch_sync(samplerQueue, ^{
    sampleFootprint();
    result = sampled;
  });
  return result;
}
void benchmark_proof_generated(void) {
  peakThroughProof = benchmark_peak();
}
@interface BenchScene : UIResponder <UIWindowSceneDelegate>
@property(nonatomic, strong) UIWindow *window;
@end
@interface Bench : UIResponder <UIApplicationDelegate>
@end
@implementation Bench
- (UISceneConfiguration *)application:(UIApplication *)application
    configurationForConnectingSceneSession:(UISceneSession *)session
    options:(UISceneConnectionOptions *)options {
  UISceneConfiguration *config =
      [[UISceneConfiguration alloc] initWithName:@"Benchmark" sessionRole:session.role];
  config.delegateClass = BenchScene.class;
  return config;
}
@end

@implementation BenchScene
- (void)scene:(UIScene *)scene willConnectToSession:(UISceneSession *)session
      options:(UISceneConnectionOptions *)connectionOptions {
  UIApplication *app = UIApplication.sharedApplication;
  self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
  UIViewController *vc = [UIViewController new];
  UITextView *view = [[UITextView alloc] initWithFrame:self.window.bounds];
  view.font = [UIFont preferredFontForTextStyle:UIFontTextStyleBody];
  vc.view = view;
  self.window.rootViewController = vc;
  [self.window makeKeyAndVisible];

  NSProcessInfo *info = NSProcessInfo.processInfo;
  NSArray *args = info.arguments;
  if (args.count < 4) {
    view.text = @"Waiting for a Recovery JoinSplit benchmark launch.";
    return;
  }
  app.idleTimerDisabled = YES;
  NSString *name = args[1], *token = args[3];
  NSUInteger workers = [args[2] integerValue];
  view.text =
      [NSString stringWithFormat:@"Measuring %@ with %lu prover workers", name,
                                 (unsigned long)workers];
  NSString *docs = NSSearchPathForDirectoriesInDomains(NSDocumentDirectory,
                                                       NSUserDomainMask, YES)
                       .firstObject;
  NSString *out = [docs
      stringByAppendingPathComponent:[token stringByAppendingString:@".json"]];
  NSString *assets = [NSBundle.mainBundle.resourcePath
      stringByAppendingPathComponent:@"Fixture"];
  BOOL cool = args.count > 4 && [args[4] isEqualToString:@"cool"];
  NSString *measurement = view.text;
  if (cool && info.thermalState != NSProcessInfoThermalStateNominal)
    view.text = @"Waiting for the phone to cool before measuring.";
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    int waited = 0;
    while (cool && waited < 90 && info.thermalState != NSProcessInfoThermalStateNominal) {
      [NSThread sleepForTimeInterval:1];
      ++waited;
    }
    dispatch_async(dispatch_get_main_queue(), ^{ view.text = measurement; });
    struct utsname hw;
    uname(&hw);
    NSMutableDictionary *log = [@{
      @"case" : name,
      @"workers" : @(workers),
      @"run_id" : token,
      @"model" : @(hw.machine),
      @"os" : info.operatingSystemVersionString,
      @"thermal_before" : @(info.thermalState),
      @"cooldown_seconds" : @(waited),
      @"low_power" : @(info.lowPowerModeEnabled),
      @"available_memory_before" : @(os_proc_available_memory()),
      @"logical_cpus" : @(info.activeProcessorCount),
      @"status" : @"running"
    } mutableCopy];
    void (^save)(void) = ^{
      NSData *data =
          [NSJSONSerialization dataWithJSONObject:log
                                          options:NSJSONWritingPrettyPrinted
                                            error:nil];
      [data writeToFile:out atomically:YES];
    };
    save();
    // Set the global Rayon pool for any nested code using the default registry.
    setenv("RAYON_NUM_THREADS", [[NSString stringWithFormat:@"%lu", (unsigned long)workers] UTF8String], 1);
    double result[3] = {0, 0, 0};
    int rc = device_case(assets.fileSystemRepresentation, name.UTF8String,
                         workers, result);
    if (series) log[@"series"] = series;
    if (peakThroughProof < 0) rc = 1;
    log[@"status"] = rc ? @"failed" : @"verified";
    log[@"prove_s"] = @(result[0]);
    log[@"verify_s"] = @(result[1]);
    log[@"bytes"] = @((NSUInteger)result[2]);
    if (peakThroughProof > 0)
      log[@"peak_footprint_through_proof_bytes"] = @(peakThroughProof);
    log[@"thermal_after"] = @(info.thermalState);
    save();
    dispatch_async(dispatch_get_main_queue(), ^{
      app.idleTimerDisabled = NO;
      view.text = log.description;
    });
  });
}
@end
int main(int argc, char **argv) {
  @autoreleasepool {
    return UIApplicationMain(argc, argv, nil, NSStringFromClass(Bench.class));
  }
}
