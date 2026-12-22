module

public import Supplement.PhysicalEnvelopeIdentificationMoment
public import Supplement.RepairSummabilityClique

/-! The extra reflected equalities in the independent-draw prefix law.
The half-operator bound is sharp on constant tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.ClosedClique
open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ)

local notation "X" => ZMod (p^(2*ℓ))
local notation "Q" => MainAnchor.paperQueries
local notation "μ" => cliqueIidLaw p ℓ

/-- The discrepancy of the two unnormalized deletions on the same law.
It is supported on a reflected equality with no original query equality. -/
noncomputable def extraWeight (z : Slot → X) : ℝ :=
  restrictW μ (symQueryEq Q) z - restrictW μ (queryEq Q) z

noncomputable def extraMass (ℓ : ℕ) : ℝ := closedMass ℓ - prefixEta ℓ

theorem extraMass_eq : extraMass ℓ = prefixEta ℓ * (1 - prefixEta ℓ) := by
  unfold extraMass closedMass prefixEta
  ring

theorem extraMass_bounds : 0 ≤ extraMass ℓ ∧ extraMass ℓ ≤ 6 / (2:ℝ)^ℓ := by
  have h := prefixEta_nonneg ℓ
  have hc : 0 ≤ 1 - prefixEta ℓ := by
    unfold prefixEta
    rw [sub_sub_cancel]
    positivity
  rw [extraMass_eq]
  refine ⟨mul_nonneg h hc,?_⟩
  calc prefixEta ℓ * (1-prefixEta ℓ) ≤ prefixEta ℓ := mul_le_of_le_one_right h (by linarith)
       _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using prefixEta_le ℓ

theorem extraWeight_nonneg (z : Slot → X) : 0 ≤ extraWeight p ℓ z := by
  unfold extraWeight restrictW
  by_cases h : queryEq Q z
  · obtain ⟨j,hj⟩ := h
    have hq : queryEq Q z := ⟨j,hj⟩
    have hs : symQueryEq Q z := ⟨j,Or.inl hj⟩
    simp only [hq,hs,ite_true,sub_self,le_refl]
  · simp only [h,ite_false,sub_zero]
    split_ifs
    · exact (μ).nonneg z
    · exact le_rfl

theorem extra_marginals :
    DeletionMarginals reservedCut (extraWeight p ℓ) (extraMass ℓ) (halfMarginal p ℓ) := by
  have six : restrictW μ (queryEq Q) = deletedWeight p ℓ := by
    funext z
    simp only [restrictW,deletedWeight,queryEq,QueryEq,paperQueries_source_eq,paperQueries_target_eq]
  have h := closed_marginals p ℓ
  have h' := deletion_marginals_iid p ℓ
  constructor
  · intro F
    simp only [extraWeight,sub_mul,sum_sub_distrib,six,h.1,h'.1,extraMass]
  · intro F
    simp only [extraWeight,sub_mul,sum_sub_distrib,six,h.2,h'.2,extraMass]

/-- The best uniform coefficient for all reserved-half observables is the
extra mass itself. Equality is attained by the two constant-one observables. -/
theorem extra_form (F G : (reservedCut.Half → X) → ℝ) :
    |reservedCut.form (signedIntegral (extraWeight p ℓ)) F G| ≤
      extraMass ℓ * (halfL2 (halfMarginal p ℓ) F * halfL2 (halfMarginal p ℓ) G) :=
  deletion_form_le reservedCut (extraWeight_nonneg p ℓ) (extraMass_bounds ℓ).1 (extra_marginals p ℓ) F G

theorem extra_form_one :
    reservedCut.form (signedIntegral (extraWeight p ℓ)) (fun _ => 1) (fun _ => 1) = extraMass ℓ := by
  change ∑ z, extraWeight p ℓ z * (1*1) = _
  simpa only [one_mul,mul_one,FiniteLaw.expect_const] using (extra_marginals p ℓ).1 (fun _ => 1)

/-- For the independent-draw prefix, the extra measure needs at most six
single-pair copies in a product of arbitrary signed slot functions. -/
theorem extra_spectator (hp2 : p ≠ 2) (h16 : 2^16 ≤ p) (h512 : p < 2^512) (f : Slot → X → ℝ) :
    |∑ z, extraWeight p ℓ z * ∏ v, f v (z v)| ≤
      (6 / (2:ℝ)^ℓ) * ∏ v, (FiniteLaw.uniform X).lpNorm (1200/17) (f v) := by
  let g := fun v x => |f v x|
  have hg v x : 0 ≤ g v x := abs_nonneg _
  have h := refl_six_nonnegative_tests p ℓ hp2 h16 h512 g hg
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h) |>.trans_eq ?_
  · change _ ≤ ∑ z, (μ).weight z * _
    apply sum_le_sum
    intro z _
    have lewt : extraWeight p ℓ z ≤ if QueryEq (z ∘ reservedCut.flip) then (μ).weight z else 0 := by
      have he : symQueryEq Q z ↔ QueryEq z ∨ QueryEq (z ∘ reservedCut.flip) := by
        simp only [symQueryEq,QueryEq,Function.comp_apply,paperQueries_source_eq,paperQueries_target_eq,exists_or]
      have hq : queryEq Q z ↔ QueryEq z := by
        simp only [queryEq,QueryEq,paperQueries_source_eq,paperQueries_target_eq]
      by_cases ha : QueryEq z <;> by_cases hb : QueryEq (z ∘ reservedCut.flip) <;>
        simp [extraWeight,restrictW,he,hq,ha,hb,(μ).nonneg z]
    rw [abs_mul,abs_of_nonneg (extraWeight_nonneg p ℓ z),Finset.abs_prod]
    exact (mul_le_mul_of_nonneg_right lewt (prod_nonneg fun v _ => hg v (z v))).trans_eq
      (by split_ifs <;> simp [g])
  · simp only [g,FiniteLaw.lpNorm,FiniteLaw.moment,abs_abs]

/-- At small primes the two deletions agree on the actual six-label law.
At a large prime use the sharp extra charge from the independent-draw law. -/
noncomputable def extraCharge (q : PrefixCoord) : ℝ :=
  if 2^16 ≤ q.1.1 then extraMass digitPairs else 0

theorem extraCharge_eq (q : PrefixCoord) :
    eventMass (prefixLaw q.1.1) (symQueryEq Q) - eventMass (prefixLaw q.1.1) (queryEq Q) = extraCharge q := by
  by_cases hp : 2^16 ≤ q.1.1
  · rw [prefixLaw,ite_eq_left hp,eventMass_closed,eventMass_six,extraCharge,ite_eq_left hp,extraMass]
  · rw [extraCharge,ite_eq_right hp,sub_eq_zero]
    exact sum_congr rfl fun z _ => prefixLaw_restrict_eq _ (Nat.lt_of_not_ge hp) z

/-- The total selection-weighted change of prefix mass at the published decay. -/
theorem extraCharge_sum :
    ∑ q, extraCharge q * MainTarget.paperSelAt (paperAtomMap Selected.Repair.blockMap) decay (.inl q) ≤
      6 / 2^70 := by
  have point (q : PrefixCoord) : extraCharge q ≤ 6 / 2^digitPairs := by
    unfold extraCharge
    split_ifs
    · exact (extraMass_bounds _).2
    · positivity
  have twice := Selected.Repair.cliqueSum_le (fun q => 2 * extraCharge q) (fun q => by
    calc 2 * extraCharge q ≤ 2 * (6 / 2^digitPairs) := mul_le_mul_of_nonneg_left (point q) (by norm_num)
         _ = _ := by rw [←mul_div_assoc, show (2:ℝ)*6=12 by norm_num])
  simp_rw [mul_assoc] at twice
  rw [←mul_sum] at twice
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
  simpa only [←mul_div_assoc, show (2:ℝ)*6=12 by norm_num] using twice

end Sarkozy.RecordInduction.ClosedClique
