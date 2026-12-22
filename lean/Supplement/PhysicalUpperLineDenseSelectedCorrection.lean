module

public import Supplement.PhysicalUpperLineDenseSelectedRows
public import Supplement.PhysicalUpperLineDenseMoments
public import Supplement.PhysicalUpperLineDenseFullGate

/-! The actual uncorrected dense LR/RL laws admit the Neumann correction
at every selected upper prime. All support, marginal, joint-density and
conditional-operator estimates in the repair are proved here. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime] (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

include hp h3 w in
theorem selected_half_moments : SelectedHalfMoments v a hn where
  mass := by
    have b := Insertion.normalizer_of_rows hn (component v a) (1/3750) (fun x hx => Insertion.component_row hp h3 w v a hn x hx false)
    exact (by norm_num : (9997:ℝ)/10000 ≤ 1-1/3750).trans b.1
  left x hx := (Insertion.component_row hp h3 w v a hn x hx false).2.trans (by norm_num)
  right x hx := (Insertion.component_row hp h3 w v a hn x hx true).2.trans (by norm_num)
  mixed z hz t ht dis := Insertion.component_mixed hp h3 w v a hn z t hz ht dis

variable (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)

private theorem ratio {r z b d : ℝ} (value : 1-b≤r ∧ r≤1+b) (total : 1-b≤z ∧ z≤1+b)
    (pos : 0<1-b) (lo : 0≤1-d) (hi : 0≤1+d) (l : (1-d)*(1+b)≤1-b) (h : 1+b≤(1+d)*(1-b)) :
    1-d ≤ r/z ∧ r/z ≤ 1+d := by
  have zp := pos.trans_le total.1
  exact ⟨(le_div_iff₀ zp).mpr ((mul_le_mul_of_nonneg_left total.2 lo).trans (l.trans value.1)),
    (div_le_iff₀ zp).mpr (value.2.trans (h.trans (mul_le_mul_of_nonneg_left total.1 hi)))⟩

private theorem diff {μ x y : ℝ} (hμ : 0≤μ)
    (hx : 1-458/1000000 ≤ x ∧ x ≤ 1+458/1000000) (hy : 1-534/1000000 ≤ y ∧ y ≤ 1+534/1000000) :
    |μ*x-μ*y| ≤ (1/1000)*(μ*y) := by
  have one : |x-y| ≤ (1/1000)*y := abs_le.mpr ⟨by linarith only [hx.1,hy.1,hy.2],by linarith only [hx.2,hy.1]⟩
  rw [←mul_sub,abs_mul,abs_of_nonneg hμ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left one hμ

theorem selected_raw_deficits (x : I → ZMod p) :
    let ν := rawPair v a hp h3 w hn
    let m := oldMarginal hn₂
    |m.weight x - mX ν x| ≤ (1/1000)*mX ν x ∧ |m.weight x - mY ν x| ≤ (1/1000)*mY ν x := by
  have raw := Insertion.raw_weights v a hp h3 w hn x
  dsimp only
  rw [Insertion.old_weight hn hn₂ h3 x,raw.1,raw.2]
  by_cases hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))
  · have oldZ := Insertion.normalizer_of_rows hn (original _) (1/4375) (Insertion.old_row hp h3 w hn)
    have old := ratio (d:=458/1000000) (Insertion.old_row hp h3 w hn x hx) oldZ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have newZ := Insertion.normalizer_of_rows hn (component v a) (1/3750) (fun q hq => Insertion.component_row hp h3 w v a hn q hq false)
    have new (flip : Bool) := ratio (d:=534/1000000) (Insertion.component_row hp h3 w v a hn x hx flip) newZ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨diff ((halfLaw hn).nonneg _) old (new false),diff ((halfLaw hn).nonneg _) old (new true)⟩
  · have zero : (halfLaw hn).weight x=0 := ite_eq_right hx
    simp only [zero,zero_mul,sub_self,abs_zero,mul_zero,le_refl,and_self]

/-- A constructive choice of the correction estimates for all physical dense
components. The only arithmetic input is the stated quadratic Weil bound. -/
noncomputable def selected_invariant_estimates : LE.InvariantEstimates (rawPair v a hp h3 w hn) (oldMarginal hn₂) := by
  have small := selected_raw_deficits v a hp h3 w hn hn₂
  have minor := (selected_half_moments v a hp h3 w hn).disjoint_lower v a hn hp h3 w
  exact LE.InvariantEstimates.of_dense224 _ _ (fun x => (small x).1) (fun x => (small x).2)
    (fun g hg => raw_contract_of_disjoint v a hp h3 w hn minor g hg.1) (raw_pair_density v a hn hp h3 w)

/-- An additive correction preserves both exact old full marginals and all
raw-pair symmetries. Its relative change is at most 2c, strictly below one. -/
theorem selected_coupling : ∃ c : ℝ, 2*c < 1 ∧ Nonempty
    (LE.InvariantCoupling (rawPair v a hp h3 w hn) (oldMarginal hn₂) c) := by
  let D := selected_invariant_estimates v a hp h3 w hn hn₂
  exact ⟨_,D.gate,D.exists_invariant_coupling⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords
open Sarkozy.PartVLaws Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper
open Sarkozy.ComparisonLawPaper Sarkozy.FirstStagePaper

/-- The four LE components and the EL component on every selected block,
with the prime, graph labellings and Weil estimates supplied by the construction. -/
noncomputable def selectedCorrections (w : Target.Weil) (A : LocalInputs) : Corrections w A :=
  let raw (b : UpperPrice.UpperBlock) (v : Fin 3) (a : Fin 4) : rawEstimates w A b v a :=
    let n := upperNe w (upperConfig A b)
    fun i => DenseMerge.selected_invariant_estimates v a (prime_ge_P3 b i)
      (blockPrimes_mod_ge _ i).1 (primeWeil w b i) (n.one _ _ i) (n.two _ _ i)
  ⟨fun b a => raw b 0 a, fun b => raw b 2 0⟩

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
