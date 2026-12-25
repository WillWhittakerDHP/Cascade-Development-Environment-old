#!/usr/bin/env bash
# Explicit Scheduler commissioning only. The filename intentionally excludes this
# step from apply.sh's default NN-name.sh set. No Cascade service is restarted.
# apply.sh already holds the deployment lock on fd 9. The worker verifies it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
exec /usr/bin/python3 -I "$here/../sbin/cascade-scheduler" --commission a5d8848f299ee6182c3c31a61b3e2a636f94ea96
