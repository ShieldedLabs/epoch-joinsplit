from pathlib import Path
import sys

p = Path(sys.argv[1])
hinoki = p.name == "hinoki"
f = p / ("src" if hinoki else "examples") / "case.rs"
s = f.read_text()
v = "fixture.decode_and_verify(bytes)" if hinoki else "key.verify(&public, bytes)"
ok = f"assert!({v})" if hinoki else v + ".unwrap()"
fail = v.replace("bytes", "&bad")
fail = "!" + fail if hinoki else fail + ".is_err()"
indices = (
    "0usize, 32, 100, bytes.len()/2, bytes.len()-1"
    if hinoki
    else "4usize, 100, 1922, 1954, 1986, bytes.len()-1"
)
assert ok in s
f.write_text(
    s.replace(
        ok,
        """{
            OK;
            if std::env::var_os("CROSS_CHECK").is_some() {
                for i in [INDICES] {
                    let mut bad=bytes.to_vec();
                    bad[i]^=1;
                    assert!(FAIL,"accepted change at {i}");
                }
                eprintln!("altered proofs rejected");
            }
        }""".replace(
            "OK", ok
        )
        .replace("INDICES", indices)
        .replace("FAIL", fail),
    )
)
