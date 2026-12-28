import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-! Strategies for the parallel GHZ game with 30, 31, 100 and 106 winning
question pairs, checked by the Lean kernel on the original game.
The matching upper bounds are not proved here. -/

open Finset
namespace GHZ

abbrev Bits (n : ℕ) := Fin n → Bool
variable {n m : ℕ}

/-- The question of the third player. -/
def third (x y : Bits n) : Bits n := fun i => x i ^^ y i

/-- The three answers win every round on the question pair `p`. -/
def wins (f g h : Bits n → Bits n) (p : Bits n × Bits n) : Prop :=
  ∀ i, (f p.1 i ^^ g p.2 i ^^ h (third p.1 p.2) i) = (p.1 i || p.2 i)

instance (f g h : Bits n → Bits n) : DecidablePred (wins f g h) := fun p => by
  unfold wins; infer_instance

/-- The set of winning question pairs. -/
def winning (f g h : Bits n → Bits n) : Finset (Bits n × Bits n) :=
  Finset.univ.filter (wins f g h)

/-- The coefficient of the monomial `∏ i ∈ S, x i` in the output bit `k` of `f`,
written as a multilinear polynomial over the field with two elements. -/
def coeff (f : Bits n → Bits n) (k : Fin n) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ T ∈ S.powerset, if f (fun i => decide (i ∈ T)) k then 1 else 0

/-- Every output bit of `f` has degree at most `d`. -/
def DegreeLE (d : ℕ) (f : Bits n → Bits n) : Prop :=
  ∀ k, ∀ S : Finset (Fin n), d < S.card → coeff f k S = 0

instance (d : ℕ) (f : Bits n → Bits n) : Decidable (DegreeLE d f) := by
  unfold DegreeLE; infer_instance

/-! ### Counting over numbers instead of bit vectors -/

def word (i : ℕ) : Bits n := fun j => Nat.testBit i j.val
def fromIndex (n : ℕ) (i : Fin m) : Bits n := word i.val

def total (m : ℕ) (f g h : Bits n → Bits n) :=
  (List.ofFn fun i : Fin m => (List.ofFn fun j : Fin m =>
    let x := fromIndex n i
    let y := fromIndex n j
    if ∀ k, (f x k ^^ g y k ^^ h (third x y) k) = (x k || y k)
    then (1 : ℕ) else 0).sum).sum

theorem total_eq (k : Bits n → Fin m) (hcard : m = 2 ^ n)
    (hi : ∀ i, k (fromIndex n i) = i) (f g h : Bits n → Bits n) :
    total m f g h = (winning f g h).card := by
  have hb : Function.Bijective (fromIndex (m := m) n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Function.LeftInverse.injective hi, by simp [Bits, hcard]⟩
  let e := Equiv.ofBijective _ hb
  rw [total, winning, card_filter, Fintype.sum_prod_type]
  simp only [List.sum_ofFn]
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  simp only [wins, e, Equiv.ofBijective_apply]

def k3 (x : Bits 3) : Fin 8 :=
  ⟨((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat) % 8, Nat.mod_lt _ (by decide)⟩

def k4 (x : Bits 4) : Fin 16 :=
  ⟨((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat) % 16,
    Nat.mod_lt _ (by decide)⟩

/-- A table of answers. Bit `j` of a number is the answer (or question) in round `j`. -/
def tab3 (v : Fin 8 → ℕ) (x : Bits 3) : Bits 3 := word (v (k3 x))
def tab4 (v : Fin 16 → ℕ) (x : Bits 4) : Bits 4 := word (v (k4 x))

/-! ### The strategies -/

def zero3 := tab3 ![0,0,0,0,0,0,0,0]
def g31 := tab3 ![0,0,0,0,0,1,2,4]
def h31 := tab3 ![4,3,3,3,4,5,6,7]
def g30 := tab3 ![0,0,0,1,0,0,0,1]
def h30 := tab3 ![2,1,2,3,6,5,6,7]

def f106 := tab4 ![6,9,6,3,6,5,6,7,9,9,10,11,12,13,14,15]
def g106 := tab4 ![0,0,0,0,0,0,0,1,0,0,0,2,0,4,8,1]
def h106 := tab4 ![0,0,0,0,0,0,0,1,0,0,0,2,0,4,8,8]
def zero4 := tab4 ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def g100 := tab4 ![0,0,0,1,0,0,0,1,0,0,0,1,4,4,4,5]
def h100 := tab4 ![10,9,10,11,6,5,6,7,10,9,10,11,14,13,14,15]

set_option maxRecDepth 4096

/-- Three rounds, 31 of 64. The first player always answers zero. -/
theorem thirtyOne : (winning zero3 g31 h31).card = 31 ∧ DegreeLE 0 zero3 := by
  refine ⟨?_, by decide +kernel⟩
  rw [← total_eq k3 (by decide) (by decide +kernel)]
  decide +kernel

/-- Three rounds, 30 of 64, all three players of degree at most two. -/
theorem thirty : (winning zero3 g30 h30).card = 30 ∧
    DegreeLE 0 zero3 ∧ DegreeLE 2 g30 ∧ DegreeLE 2 h30 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [← total_eq k3 (by decide) (by decide +kernel)]
  decide +kernel

/-- Four rounds, 106 of 256. -/
theorem hundredSix : (winning f106 g106 h106).card = 106 := by
  rw [← total_eq k4 (by decide) (by decide +kernel)]
  decide +kernel

/-- Four rounds, 100 of 256, all three players of degree at most two. -/
theorem hundred : (winning zero4 g100 h100).card = 100 ∧
    DegreeLE 0 zero4 ∧ DegreeLE 2 g100 ∧ DegreeLE 2 h100 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [← total_eq k4 (by decide) (by decide +kernel)]
  decide +kernel

end GHZ
