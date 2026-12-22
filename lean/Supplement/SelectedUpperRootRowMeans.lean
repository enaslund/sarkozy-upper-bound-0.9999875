module

public import Supplement.SelectedUpperRootFrameForm
public import Supplement.SelectedUpperLayerTranslation
public import Sarkozy.PositiveRoots.CoherentGradedMeans
public import Mathlib.Data.Nat.Choose.Sum

/-! Direct Weil bounds for the LL20 and LL22 star rows under their physical half laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
  Sarkozy.PositiveRoots.CoherentFrame
open scoped InnerProductSpace

def rowPrice : Cut → ℕ | .chamber => 417792 | .layer => 184320
private def cardSum (m : ℕ) := ∑ n ∈ range (m+1), m.choose n • n
variable (c : Cut) {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) := EuclideanSpace ℝ (Site c → ZMod p)
noncomputable abbrev star (p : ℕ) [Fact p.Prime] := starFunction (F:=ZMod p) (physical c).Nset (starCoef (p:=p) (physical c))

private theorem cardinal_sum : ∑ i : Site c, ∑ S ∈ ((physical c).Nset i).powerset, S.card = rowPrice c := by
  simp_rw [sum_powerset_apply_card (fun n => n)]
  change ∑ i,cardSum ((physical c).Nset i).card=rowPrice c
  have hN (i : Site c) : ((physical c).Nset i).card=(neighbourhood (table c) (code c i)).card :=
    (card_map (code c).toEmbedding).symm.trans (congrArg Finset.card (tab_neighbours c i))
  simp_rw [hN]
  rw [(code c).sum_comp (fun i => cardSum (neighbourhood (table c) i).card)]
  cases c <;> decide +kernel

theorem pointwise (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (x : Site c → ZMod p) (hx : Function.Injective x) :
    |star c p x| ≤ (rowPrice c:ℝ)*rp p := by
  have hr : 0≤rp p := by unfold rp; positivity
  have h1 : rp p ≤ 1 := (FE.rate hp).trans (by norm_num)
  have hi : (p:ℝ)⁻¹ ≤ rp p := by
    rw [←rp_sq]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hr]
  have ht (i : Site c) (J : Finset (Site c)) (hJ : J ∈ ((physical c).Nset i).powerset.filter (fun J => J.Nonempty)) :
      |starCoef (p:=p) (physical c) i J * starTrace (J.image x)| ≤ (J.card:ℝ)*rp p := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hJ
    have hcap := (card_le_card (mem_powerset.mp hs)).trans (degree c i)
    have he := abs_starMean_graded hw hn x hx.injOn
    rw [starMean_eq_starTrace J x hx.injOn] at he
    rw [abs_mul]
    apply (mul_le_mul (starCoef_abs_le (physical c) i J) he (abs_nonneg _) (by norm_num)).trans
    rw [one_mul]
    have hj := card_pos.mpr hn
    interval_cases h : J.card <;> norm_num [gradedStarPrice] <;> linarith
  unfold star starFunction
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i, ∑ J ∈ ((physical c).Nset i).powerset, (J.card:ℝ)*rp p := by
          apply sum_le_sum
          intro i _
          apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (ht i)).trans ?_)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
       _ = (rowPrice c:ℝ)*rp p := by
          simp only [←sum_mul]
          have h := congrArg (fun n : ℕ => (n:ℝ)) (cardinal_sum c)
          push_cast at h
          rw [h]

theorem row_norm (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    ‖l2Map ((physical c).halfLaw hne) (star c p)‖ ≤ (rowPrice c:ℝ)*rp p := by
  let μ := (physical c).halfLaw hne
  apply le_of_sq_le_sq _ (by unfold rp; positivity)
  rw [norm_l2Map_sq,←μ.expect_const (((rowPrice c:ℝ)*rp p)^2)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases h0 : μ.weight x=0
  · change μ.weight x * _ ≤ μ.weight x * _
    simp [h0]
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    have h := pointwise c hp hw x (injective_of_halfLaw_ne_zero (physical c) hne h0)
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem row_mean (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    |⟪cutOne (physical c) hne,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤ (rowPrice c:ℝ)*rp p := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_cutOne (physical c) hne,one_mul]
  exact row_norm c hp hw hne

theorem row_mixed (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)
    (v : Space c p) (hv : ⟪v,cutOne (physical c) hne⟫_ℝ=0) :
    |⟪v,starOp (physical c) hne (cutOne (physical c) hne)⟫_ℝ| ≤ ((rowPrice c:ℝ)*rp p)*‖v‖ := by
  rw [stars_c (physical c) (by omega) hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (row_norm c hp hw hne) (norm_nonneg _)).trans_eq (mul_comm ..))

end Sarkozy.RecordInduction.UpperPrime.RootFrame
