import Quantum
import ModelConstants
import ModelHamiltonian
import SU3

set_option maxRecDepth 3000

open MillenniumYangMillsDefs Real

abbrev PoincareGroup := Spacetime

noncomputable instance : Group PoincareGroup where
  mul x y := x + y; one := 0; inv x := -x
  mul_assoc := add_assoc; one_mul := zero_add; mul_one := add_zero
  inv_mul_cancel := neg_add_cancel

noncomputable def gell_mann_generator (i : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match i.val with
  | 0 => !![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![(0 : ℂ), -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | 2 => !![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![(0 : ℂ), 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![(0 : ℂ), 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | 5 => !![(0 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![(0 : ℂ), 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | _ => let c : ℂ := 1 / (↑(Real.sqrt 3) : ℂ); !![c, 0, 0; 0, c, 0; 0, 0, -2 * c]

noncomputable def flavor_to_generator (f : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  gell_mann_generator ⟨f % 8, Nat.mod_lt f (by decide)⟩




