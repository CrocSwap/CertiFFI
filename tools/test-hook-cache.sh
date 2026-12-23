#!/usr/bin/env bash
# lake_cache_off in reference-transaction.sh (Doug D3608): which Lake configs a land refuses.
set -u
L=$(cd "$(dirname "$0")/.." && pwd); source <(sed -n "/^lake_cache_off()/,/^}/p" "$L/tools/reference-transaction.sh")
T=$(mktemp -d /tmp/test-hook-cache.XXXXXX) || exit 2; fails=0
c() {  # $1 = ok|refuse, $2 = case, $3 = lakefile.toml text
  printf "$3" > "$T/lakefile.toml"; local v; v=$(lake_cache_off "$T")
  if { [ "$1" = ok ] && [ -z "$v" ]; } || { [ "$1" = refuse ] && [ -n "$v" ]; }; then echo "PASS $2: ${v:-ok}"; else echo "MISS $2: ${v:-ok}"; fails=$((fails + 1)); fi; }
N='name = "X"\n'
c ok absent "$N"; c ok false "${N}enableArtifactCache = false\n"; c ok "restoreAllArtifacts alone" "${N}restoreAllArtifacts = true\n"
c refuse true "${N}enableArtifactCache = true\n"; c refuse "true with ?" "${N}\"enableArtifactCache?\" = true\n"
c refuse "false plus ? true" "${N}enableArtifactCache = false\n\"enableArtifactCache?\" = true\n"
c refuse string "${N}enableArtifactCache = \"false\"\n"; c refuse "number 0" "${N}enableArtifactCache = 0\n"
c refuse malformed "${N}enableArtifactCache = = \n"; c refuse "duplicate key" "${N}enableArtifactCache = false\nenableArtifactCache = true\n"
echo x > "$T/lakefile.lean"; c refuse "lakefile.lean present" "$N"; rm "$T/lakefile.lean"
rm "$T/lakefile.toml"; [ -n "$(lake_cache_off "$T")" ] && echo "PASS missing file refused" || { echo "MISS missing file"; fails=$((fails + 1)); }
rm -rf -- "$T"; echo "test-hook-cache: $([ $fails = 0 ] && echo OK || echo "$fails failures")"; exit $((fails > 0))
