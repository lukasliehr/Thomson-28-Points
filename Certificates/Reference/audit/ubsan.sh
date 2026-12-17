#!/usr/bin/env bash
exec "${UBSAN_CXX:-g++}" -fsanitize=undefined -fno-sanitize-recover=all "$@"
