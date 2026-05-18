import re

with open('src/BridgeToClay.lean', 'r') as f:
    bridge = f.read()

# Get contents of ModelHamiltonian
with open('src/ModelHamiltonian.lean', 'r') as f:
    model = f.read()

# Things to move:
to_move = [
    r'(def basisVector.*?symm \(Pi\.single i 1\))',
    r'(noncomputable def Model4FieldOperators.*?\}\n)',
    r'(noncomputable def Δ_gap.*?norm_num\n)',
    r'(instance instNontrivialHilbert.*?inferInstance)',
    r'(structure YangMillsVacuum.*?\(\)\n)',
    r'(instance Model4Theory\.nontrivial.*?instNontrivialHilbert\n)'
]

moved_content = []
for tm in to_move:
    match = re.search(tm, bridge, re.DOTALL)
    if match:
        extracted = match.group(1)
        moved_content.append(extracted)
        bridge = bridge.replace(extracted, "")

# Add to model
with open('src/ModelHamiltonian.lean', 'w') as f:
    f.write(model + "\n\n" + "\n\n".join(moved_content))

with open('src/BridgeToClay.lean', 'w') as f:
    f.write(bridge)
print("Done")
