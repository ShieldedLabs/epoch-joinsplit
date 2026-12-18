"""Exercise rejection of altered proofs in the staged Mac driver."""

import sys
from pathlib import Path

from edits import patch

crate = Path(sys.argv[1])
if crate.name == "hinoki":
    driver = crate / "src/case.rs"
    ok = "assert!(fixture.decode_and_verify(bytes))"
    fail = "!fixture.decode_and_verify(&bad)"
    indices = "0usize, 32, 100, bytes.len()/2, bytes.len()-1"
else:
    driver = crate / "examples/case.rs"
    ok = "key.verify(&public, bytes).unwrap()"
    fail = "key.verify(&public, &bad).is_err()"
    indices = "4usize, 100, 1922, 1954, 1986, bytes.len()-1"

check = f"""{{
            {ok};
            if std::env::var_os("CROSS_CHECK").is_some() {{
                for i in [{indices}] {{
                    let mut bad=bytes.to_vec();
                    bad[i]^=1;
                    assert!({fail},"accepted change at {{i}}");
                }}
                eprintln!("altered proofs rejected");
            }}
        }}"""
patch(driver, (ok, check))
