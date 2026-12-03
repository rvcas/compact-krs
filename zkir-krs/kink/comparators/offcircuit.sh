#!/bin/sh
set -eu

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
if [ -x "$REPO_ROOT/target/release/zkir-krs-compare" ]; then
  exec "$REPO_ROOT/target/release/zkir-krs-compare" offcircuit
elif [ -x "$REPO_ROOT/target/debug/zkir-krs-compare" ]; then
  exec "$REPO_ROOT/target/debug/zkir-krs-compare" offcircuit
else
  printf '{"end":"unavailable","readings":[],"reason":"zkir-krs-compare binary not built; run `cargo build -p zkir-krs-compare`"}\n'
fi
