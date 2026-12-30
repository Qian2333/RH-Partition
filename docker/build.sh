#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tag=rh-lean4-base:4.35.0
push=false
args=()
while (($#)); do
    case "$1" in
        --tag) tag=$2; shift 2 ;;
        --push) push=true; shift ;;
        --workers) args+=(--build-arg "WORKERS=$2"); shift 2 ;;
        --os-image) args+=(--build-arg "OS_IMAGE=$2"); shift 2 ;;
        --elan-installer) args+=(--build-arg "ELAN_INSTALLER=$2"); shift 2 ;;
        --mathlib-cache-url) args+=(--build-arg "MATHLIB_CACHE_URL=$2"); shift 2 ;;
        --cache-from|--cache-to) args+=("$1" "$2"); shift 2 ;;
        *) echo "Unknown argument $1" >&2; exit 2 ;;
    esac
done
[[ ${tag##*/} == *:* ]] || { echo 'Specify an explicit image tag' >&2; exit 2; }
docker build -f docker/Dockerfile --target runtime -t "$tag-runtime" "${args[@]}" .
docker build -f docker/Dockerfile --target catalog -t "$tag" "${args[@]}" .
if "$push"; then
    docker push "$tag-runtime"
    docker push "$tag"
fi
