#!/bin/sh
set -eu

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
if [ -x "$REPO_ROOT/target/release/compact-krs-compare" ]; then
  exec "$REPO_ROOT/target/release/compact-krs-compare" klower-offcircuit
elif [ -x "$REPO_ROOT/target/debug/compact-krs-compare" ]; then
  exec "$REPO_ROOT/target/debug/compact-krs-compare" klower-offcircuit
else
  printf '{"end":"unavailable","readings":[],"reason":"compact-krs-compare binary not built; run `cargo build --release -p compact-krs-compare`"}\n'
fi
