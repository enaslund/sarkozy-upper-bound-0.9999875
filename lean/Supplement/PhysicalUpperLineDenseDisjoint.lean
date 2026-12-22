module

public import Supplement.PhysicalUpperLineDenseGramTest

/-! For two right-hand halves, sharing any of their eighteen labels has
stationary mass at most 324/p. The comparison of two-step weights can
therefore be restricted to disjoint feasible pairs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.SpectralC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

private theorem raw_right_uniform (j : I) (f : ZMod p → ℝ) :
    (margY (rawPair v a hp hp3 w hn)).expect (fun y => f (y j)) = (FiniteLaw.uniform (ZMod p)).expect f := by
  let ν := rawPair v a hp hp3 w hn
  apply vertex_uniform_of_translation
  intro c y
  apply OneWayData.mY_inv (ν := ν) (LE.shift c) (LE.shift c)
  intro x y
  have shift := rawPair_affine (v := v) (a := a) (hp := hp) (hp3 := hp3) (w := w) (hn := hn)
    (1:ZMod p) c (by simp) x y
  have act (t : I → ZMod p) : affLab (1:ZMod p) c t = LE.shift c t := by
    funext j
    change 1*t j+c=t j+c
    rw [one_mul]
  rw [act,act] at shift
  exact shift

/-- The union bound uses unconditional single-vertex uniformity under
simultaneous translation of the actual raw pair. -/
theorem shared_label_mass (z : I → ZMod p) :
    let ν := rawPair v a hp hp3 w hn
    (∑ y : SY ν, if ∃ i j, z i=y.1 j then (resY ν).weight y else 0) ≤ 324/p := by
  classical
  let ν := rawPair v a hp hp3 w hn
  let term (i j : I) (y : I → ZMod p) := if z i=y j then mY ν y else 0
  have nonneg (i j y) : 0 ≤ term i j y := by dsimp only [term]; split <;> first | exact mY_nonneg _ _ | rfl
  have single (i j : I) : ∑ y, term i j y = 1/p := by
    have h := raw_right_uniform v a hp hp3 w hn j (fun t => if z i=t then 1 else 0)
    rw [FiniteLaw.expect_uniform] at h
    simpa [FiniteLaw.expect, margY, mul_ite, term, ZMod.card, one_div] using h
  have indicator (y : I → ZMod p) : (if ∃ i j, z i=y j then mY ν y else 0) ≤ ∑ i, ∑ j, term i j y := by
    split
    · rename_i hit
      obtain ⟨i,j,hij⟩ := hit
      have h := single_le_sum (s := univ) (f := fun k => term i k y) (fun k _ => nonneg i k y) (mem_univ j)
      rw [show term i j y=mY ν y by simp [term,hij]] at h
      exact h.trans (single_le_sum (fun i _ => sum_nonneg fun j _ => nonneg i j y) (mem_univ i))
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg i j y
  calc
    _ = ∑ y, if ∃ i j, z i=y j then mY ν y else 0 := sum_SY ν _ (fun y hy => by simp [hy])
    _ ≤ ∑ y, ∑ i, ∑ j, term i j y := sum_le_sum fun y _ => indicator y
    _ = ∑ i, ∑ j, ∑ y, term i j y := by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [single,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- For the physical 18-site kernels, a comparison of the conditional pair
weights away from all shared labels implies the full mean-zero norm bound. -/
theorem raw_contract_of_disjoint
    (minor : let ν := rawPair v a hp hp3 w hn
      ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) →
        63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t)
    (g : SY (rawPair v a hp hp3 w hn) → ℝ) (hg : (resY (rawPair v a hp hp3 w hn)).expect g=0) :
    let ν := rawPair v a hp hp3 w hn
    nrm (resX ν) (condA ν g) ≤ (1/4)*nrm (resY ν) g := by
  let ν := rawPair v a hp hp3 w hn
  apply contraction_of_minorization ν (fun z t => ∃ i j, z.1 i=t.1 j) _ _ g hg
  · intro z
    apply (shared_label_mass v a hp hp3 w hn z.1).trans
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    apply (div_le_iff₀ hp0).mpr
    have hi : (20736:ℝ) ≤ p := by exact_mod_cast (le_trans (by decide : 20736 ≤ P3) hp)
    linarith
  · intro z t disj
    exact minor z t fun i j eq => disj ⟨i,j,eq⟩

variable (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)

/-- Three pointwise sufficient tests on a selected component. The third compares the
physical two-step mass of two disjoint right halves to their independent mass. -/
structure PointwiseTests : Prop where
  marginals : let ν := rawPair v a hp hp3 w hn
    ∀ x ∈ injLabellings (ZMod p) (halfGraph (isRL v)),
      |(oldMarginal hn₂).weight x - mX ν x| ≤ (1/2048)*mX ν x ∧
      |(oldMarginal hn₂).weight x - mY ν x| ≤ (1/2048)*mY ν x
  disjoint : let ν := rawPair v a hp hp3 w hn
    ∀ z t : SY ν, (∀ i j, z.1 i ≠ t.1 j) →
      63/64*(resY ν).weight z*(resY ν).weight t ≤ twoStep ν z t

theorem PointwiseTests.component (h : PointwiseTests v a hp hp3 w hn hn₂) :
    ComponentTests v a hp hp3 w hn hn₂ where
  left x hx := (h.marginals x hx).1
  right x hx := (h.marginals x hx).2
  contract g hg := raw_contract_of_disjoint v a hp hp3 w hn h.disjoint g hg.1

end Sarkozy.RecordInduction.UpperRepair.DenseMerge

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Sarkozy.PartVLaws Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper
open Sarkozy.ComparisonLawPaper Sarkozy.FirstStagePaper

/-- The three pointwise comparisons on each of the four LE components and
the one EL component, on the primes of the selected physical blocks. -/
def PointwiseRawTests (w : Target.Weil) (A : LocalInputs) : Prop :=
  let test := fun (b : UpperPrice.UpperBlock) (v : Fin 3) (a : Fin 4) =>
    let hn := upperNe w (upperConfig A b)
    ∀ i, DenseMerge.PointwiseTests v a (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
      (hn.one _ _ i) (hn.two _ _ i)
  (∀ b a, test b 0 a) ∧ (∀ b, test b 2 0)

theorem PointwiseRawTests.toRawTests {w : Target.Weil} {A : LocalInputs} (h : PointwiseRawTests w A) :
    RawTests w A :=
  ⟨fun b a i => (h.1 b a i).component .., fun b i => (h.2 b i).component ..⟩

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
