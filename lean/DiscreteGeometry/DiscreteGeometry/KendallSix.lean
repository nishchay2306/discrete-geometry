import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Paper 195. Conjecture 3.8 of arXiv:2303.02349, matrix assertion at p = 3. -/
namespace DiscreteGeometry.KendallSix

noncomputable section
open Classical

abbrev G := Equiv.Perm (Fin 6)

/-- The three consecutive pairs of positions. -/
def block (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩

/-- Young subgroup for (2,2,2), preserving each pair setwise. -/
def young : Subgroup G where
  carrier := {g | ∀ i, block (g i) = block i}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa using (ha (a⁻¹ i)).symm

abbrev X := Quotient (QuotientGroup.rightRel young)
def coset (g : G) : X := Quotient.mk _ g

instance : Fintype X := Fintype.ofSurjective coset (fun x => Quotient.exists_rep x)

theorem same_coset (g h : G) : coset g = coset h ↔ ∀ i, block (g i) = block (h i) := by
  rw [coset, coset, Quotient.eq, QuotientGroup.rightRel_apply]
  constructor
  · intro ha i
    simpa using (ha (g i)).symm
  · intro he i
    simpa using (he (g⁻¹ i)).symm

def label (x : X) (i : Fin 6) : Fin 3 :=
  Quotient.lift (fun g : G => block (g i))
    (fun a b h => (same_coset a b).mp (Quotient.sound h) i) x

/-- Right multiplication on H-backslash-G. -/
def act (s : G) : X → X :=
  Quotient.lift (fun g => coset (g * s)) (by
    intro a b h
    exact (same_coset _ _).mpr fun i => (same_coset a b).mp (Quotient.sound h) (s i))

def rho (s : G) : Matrix X X ℤ := Matrix.of fun x y => if act s x = y then 1 else 0

theorem row (s : G) (v : X → ℤ) (x : X) : (rho s).mulVec v x = v (act s x) := by
  simp [Matrix.mulVec, dotProduct, rho]

/-- Identity plus the five adjacent-transposition matrices, with multiplicity. -/
def M : Matrix X X ℤ :=
  rho 1 + ∑ i : Fin 5, rho (Equiv.swap i.castSucc i.succ)

def cosetWeight (a b c d e f : Fin 3) : ℤ :=
  let δ (x y : Fin 3) : ℤ := if x = y then 1 else 0
  δ a b * (δ c f * δ d e - δ c e * δ d f) +
    δ a c * (δ b d * δ e f - δ b f * δ d e) +
    δ b c * (δ a e * δ d f - δ a d * δ e f) +
    δ c e * δ a d * δ b f - δ c f * δ b d * δ a e

/-- A counterexample to the matrix assertion of Conjecture 3.8 at $p=3$.
The word $001212$ witnesses nonvanishing. The identity and the five adjacent
swaps give the six summands, including repetitions when a swap fixes a word.
The kernel identity holds even without the multiplicity restriction on the labels. -/
theorem cosetWeight_counterexample :
    cosetWeight 0 0 1 2 1 2 ≠ 0 ∧
    ∀ a b c d e f : Fin 3,
      cosetWeight a b c d e f + cosetWeight b a c d e f + cosetWeight a c b d e f +
      cosetWeight a b d c e f + cosetWeight a b c e d f + cosetWeight a b c d f e = 0 := by
  constructor
  · decide
  intro a b c d e f
  simp only [cosetWeight, eq_comm]
  ring

def v (x : X) : ℤ := cosetWeight (label x 0) (label x 1) (label x 2)
  (label x 3) (label x 4) (label x 5)

theorem nonzero : v ≠ 0 := by
  intro h
  exact cosetWeight_counterexample.1 (congrFun h (coset (Equiv.swap 3 4)))

theorem kernel : M.mulVec v = 0 := by
  funext x
  induction x using Quotient.inductionOn with
  | _ g =>
    change M.mulVec v (coset g) = 0
    simp only [M, Matrix.add_mulVec, Pi.add_apply,
      row, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_assoc]
    exact cosetWeight_counterexample.2 (block (g 0)) (block (g 1)) (block (g 2))
      (block (g 3)) (block (g 4)) (block (g 5))

theorem determinant_zero : M.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, nonzero, kernel⟩

end
end DiscreteGeometry.KendallSix
