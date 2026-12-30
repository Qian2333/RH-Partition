#!/bin/bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
exec python3 -B "$here/grade_problem.py" "${RH_SUBMISSION:-/work/submission}" \
    --logs "${RH_LOGS:-/logs/verifier}"
