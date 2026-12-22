module

public import Supplement.SelectedUpperRowLayerFoldVerified
public import Sarkozy.JointRows.StarFeaturesAllPrimes
public import Sarkozy.JointRows.StarExpansion

/-! The conditional column mass has an exact expansion in mean-zero
functions of subsets of the exposed row. Signs of the two physical graphs
are subtracted before taking the norm of each subset's coefficient. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y)
open Exterior (Sign)
variable {p : ℕ} [Fact p.Prime]
abbrev Sites (p : ℕ) [Fact p.Prime] := Fin 6 → FiniteLaw (ZMod p)

noncomputable abbrev sites (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (i : Fin 6) := coord hp h3 W b hb (order.symm i)

noncomputable def column (ν : Sites p) (s : Sign) (x : Flat p) (j : Fin 6) : ℝ :=
  (ν j).expect fun t=>∏ i, (1+(s i j:ℝ)*chiR p (t-x i))

def principal (s : Sign) (T : Finset (Fin 6)) (j : Fin 6) : ℤ := ∏ i∈T,s i j

noncomputable def complement (ν : Sites p) (s : Sign) (T : Finset (Fin 6)) (j : Fin 6) (t : ZMod p) : ℝ :=
  ∏ i∈univ \ T,(1+(s i j:ℝ)*mchi (ν i) t)

noncomputable def amp (ν : Sites p) (T : Finset (Fin 6)) (t : ZMod p) : ℝ :=
  ∑ j, ((p:ℝ)*(ν j).weight t) *
    ((principal sign T j:ℝ)*complement ν sign T j t -
     (principal matchSign T j:ℝ)*complement ν matchSign T j t)

noncomputable def diff (ν : Sites p) (x : Flat p) := ∑ j,(column ν sign x j-column ν matchSign x j)

theorem change_measure (μ : FiniteLaw (ZMod p)) (f : ZMod p→ℝ) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>((p:ℝ)*μ.weight t)*f t) = μ.expect f := by
  rw [FiniteLaw.expect_uniform,ZMod.card]
  unfold FiniteLaw.expect
  rw [div_eq_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero),Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  ring

private theorem expand (ν : Sites p) (s : Sign) (x : Flat p) (j : Fin 6) (t : ZMod p) :
    (∏ i, (1+(s i j:ℝ)*chiR p (t-x i))) = ∑ T : Finset (Fin 6),
      (principal s T j:ℝ)*complement ν s T j t*∏ i∈T,phi (ν i) t (x i) := by
  have split (i : Fin 6) : 1+(s i j:ℝ)*chiR p (t-x i) =
      ((s i j:ℝ)*phi (ν i) t (x i))+(1+(s i j:ℝ)*mchi (ν i) t) := by unfold phi;ring
  simp_rw [split]
  rw [Finset.prod_add]
  simp only [powerset_univ]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib,principal,Int.cast_prod]
  unfold complement
  ring

theorem expansion (ν : Sites p) (x : Flat p) :
    diff ν x=∑ T : Finset (Fin 6),wOp ν T (amp ν T) x := by
  have formula (s : Sign) (j : Fin 6) : column ν s x j=(FiniteLaw.uniform (ZMod p)).expect
      (fun t=>((p:ℝ)*(ν j).weight t)*∏ i,(1+(s i j:ℝ)*chiR p (t-x i))) := (change_measure _ _).symm
  unfold diff
  simp_rw [formula]
  simp only [wOp,amp,FiniteLaw.expect_uniform,ZMod.card,sum_mul]
  simp_rw [expand ν]
  simp only [←sub_div,←sum_sub_distrib,mul_sum,←sum_div]
  rw [sum_comm]
  apply congrArg (· / (p:ℝ))
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro j _
  ring

/-- Absolute principal price on a single exact support and site, with
one thousandth allocated to its complementary means. -/
def allowance (T : Finset (Fin 6)) (j : Fin 6) : ℚ :=
  |((principal sign T j-principal matchSign T j:ℤ):ℚ)| + 1/1000

def active := (univ : Finset (Finset (Fin 6))).erase ∅

set_option maxHeartbeats 0 in
theorem support_budget : ∑ T∈active,(∑ j,allowance T j)^2 ≤ 110 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
