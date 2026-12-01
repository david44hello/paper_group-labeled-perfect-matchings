# Comparing the Lean statements

`GroupMatching/Paper/Challenge.lean` states every theorem of `lean/GroupMatching/Paper/Statements.lean`
with its proof left open (`sorry`). It imports definitions only, no proof file. `comparator.json`
lists the theorems to compare and the three permitted axioms.

To run the comparison on Linux (Git, elan and bubblewrap), from the root of the checked-out
repository:

```sh
set -eu
work=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$work"
cp comparator/GroupMatching/Paper/Challenge.lean "$work/GroupMatching/Paper/Challenge.lean"
cp comparator/comparator.json "$work/comparator.json"
cd "$work"
lake exe cache get
lake comparator --config=comparator.json --paranoid
```

A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
