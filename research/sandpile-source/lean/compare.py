#!/usr/bin/env python3
"""Compare the definitions in Lean with a plain simulation. Usage: compare.py LEAN (in the folder with the .olean files)"""
import re
import subprocess
import sys

STEPS, SITES, FAR = 9, 6, 400
with open("Compare.lean", "w") as out:
    out.write(f"""import Race
#eval IO.println s!"{{(List.range {STEPS}).map fun t => (List.range {2 * SITES + 1}).map fun (i : Nat) => Sand.pile t (Int.ofNat i - {SITES})}}"
#eval IO.println s!"{{(List.range {FAR + 1}).map Sand.arrival}}"
""")
text = subprocess.run([sys.argv[1], "Compare.lean"], capture_output=True, text=True, check=True).stdout
numbers = [int(x) for x in re.findall(r"\d+", text)]

size = FAR + 3
h = {i: 0 for i in range(-size, size + 1)}
rows, times, t = [], [0], 0
while len(times) <= FAR:
    if t < STEPS:
        rows += [h[i] for i in range(-SITES, SITES + 1)]
    reach = len(times)
    top = [i for i in range(-reach, reach + 1) if i == 0 or h[i] >= 2]
    for i in top:
        h[i] -= 2
        h[i - 1] += 1
        h[i + 1] += 1
    h[0] = 0
    t += 1
    if h[reach] or h[-reach]:
        times.append(t)
assert numbers == rows + times
print(f"PASSED: the rule in Lean agrees for {STEPS} times, the formula for every distance up to {FAR} (step {t})")
