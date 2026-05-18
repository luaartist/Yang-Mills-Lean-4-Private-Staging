with open('src/ModelHamiltonian.lean', 'r') as f:
    text = f.read()

# remove from noncomputable instance Model4Theory to the end
idx = text.find('noncomputable instance Model4Theory')
if idx != -1:
    text = text[:idx]

text += """
noncomputable instance Model4Theory : YangMillsVacuum 729 where
  hilbertSpace := EuclideanSpace ℝ (Fin 729)
  normedAddCommGroup := inferInstance
  innerProd    := PiLp.innerProductSpace (fun _ => ℝ)
  vacuum_state := Model4Vacuum
  H            := Model4Hamiltonian
  H_vac_zero   := Model4Hamiltonian_vacuum_zero
  physicalSpace := activePhysicalSubspace
  mass_gap     : ℝ := active_mass_gap
  gap_pos      := by
    change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  mass_gap_eq  := by
    intro ψ hψ
    rw [Model4_mass_gap_bound ψ hψ]
  localOperators := Unit
  localOperators_locality := ()

instance Model4Theory.nontrivial : Nontrivial (Model4Theory.hilbertSpace) :=
  instNontrivialHilbert
"""

with open('src/ModelHamiltonian.lean', 'w') as f:
    f.write(text)

print("Fixed")
