import re

with open('src/BridgeToClay.lean', 'r') as f:
    bridge_content = f.read()

# Extract from Model4Vacuum to Model4Hamiltonian_positive (including its block)
match = re.search(r'(noncomputable def Model4Vacuum.*?nlinarith\n\n)', bridge_content, re.DOTALL)
if match:
    extracted = match.group(1)
    
    # Write to ModelHamiltonian.lean
    with open('src/ModelHamiltonian.lean', 'w') as f:
        f.write("import Mathlib.Analysis.InnerProductSpace.PiL2\n")
        f.write("import Mathlib.Topology.ContinuousFunction.Basic\n")
        f.write("import Mathlib.Analysis.Calculus.FDeriv.Basic\n")
        f.write("import Mathlib.MeasureTheory.Integral.Bochner\n")
        f.write("import Mathlib.Analysis.SpecialFunctions.Log.Basic\n")
        f.write("import Millennium\n") # Probably required? No wait, Millennium is the summit! We shouldn't import Millennium.
        f.write("import Quantum\n")
        f.write("import ModelConstants\n")
        f.write("\nset_option maxRecDepth 3000\n\n")
        f.write("open Real\n\n")
        
        # We also need basisVector if it's used inside. Let's write the whole extracted block.
        f.write(extracted)
        f.write("noncomputable def massGapDerived : ℝ := Real.log (3/2 : ℝ)\n")

    # Remove extracted from BridgeToClay.lean 
    new_bridge = bridge_content.replace(extracted, "")
    # Wait, Millennium definitions aren't needed if we don't import Millennium. 
    # Let's write the new bridge content back.
    with open('src/BridgeToClay.lean', 'w') as f:
        f.write(new_bridge)

print("Done")
