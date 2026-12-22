module

public import Supplement.PhysicalCliqueSixAtom
public import Supplement.PhysicalEnvelopeIdentificationAllowance

/-! Mixed spectator and diagonal prices for the six-query clique deletion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.PaperClique

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CliqueDeletion Sarkozy.DensityMoments
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.ComparisonLawPaper

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem six_spectator (p m : ℕ) [Fact p.Prime] (h2 : p≠2) (h16 : 2^16≤p)
    (h512 : p<2^512) (f : Slot → ZMod (p^(2*m)) → ℝ) :
    |∑ z, deletedWeight p m z * ∏ v, f v (z v)| ≤ (6/2^m) *
      ∏ v, (FiniteLaw.uniform _).lpNorm (1200/17) (f v) := by
  let g := fun v x => |f v x|
  have h := sum_le_sum (s:=univ) (fun z _ => mul_le_mul_of_nonneg_right
    (deletedWeight_le_sum p m z) (prod_nonneg (s:=univ) (fun v _ => abs_nonneg (f v (z v)))))
  simp_rw [sum_mul] at h
  rw [sum_comm] at h
  have hg j := (le_abs_self _).trans (queryEqMeasure_moment p m h2 h16 h512 j g)
  have hsum := sum_le_sum (s:=univ) (fun j _ => hg j)
  simp only [sum_const,card_univ,DensityMoments.card_chamber,nsmul_eq_mul,Nat.cast_ofNat,g,
    FiniteLaw.lpNorm,FiniteLaw.moment,abs_abs] at hsum
  calc _ ≤ ∑ z, |deletedWeight p m z * ∏ v, f v (z v)| := abs_sum_le_sum_abs _ _
       _ = ∑ z, deletedWeight p m z * ∏ v, |f v (z v)| := by
         simp only [abs_mul,abs_of_nonneg (deletedWeight_nonneg p m _),Finset.abs_prod]
       _ ≤ _ := h.trans (hsum.trans_eq (by unfold FiniteLaw.lpNorm FiniteLaw.moment;ring))

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)
local notation "p" => Subtype.val (Subtype.val q)
local notation "Y" => AtomLabel paperM0 (paperAtomMap blockOf) (Sum.inl q)
local notation "P" => prefixAtomLaw blockOf q
local notation "Q" => MainAnchor.paperQueries
local notation "D" => cliqueDeletion blockOf q

/-- On independent draws the unnormalized exception costs six copies. -/
theorem large_spectator (hp : 2^16 ≤ p) (f : Slot → Y → ℝ) :
    |∑ z, restrictW P (queryEq Q) z * ∏ v, f v (z v)| ≤ (6/2^digitPairs) *
      ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  have h := six_spectator p digitPairs (prefixCoord_ne_two q) hp (paperJ0_lt_P4 q.1)
    (fun v x => f v (ClosedClique.alphabet blockOf q x))
  simp only [uniform_lpNorm_comp_equiv] at h
  rw [query_restriction blockOf q hp]
  refine h.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun v _ => (FiniteLaw.uniform Y).lpNorm_nonneg _ (f v))
    (fun v _ => (FiniteLaw.uniform Y).lpNorm_mono (by norm_num) ?_ (f v))) (by positivity))
  norm_num [params]

/-- The exceptional mass on the small-prime law is the same restriction as
the reflection-closed event, also on tuples of zero weight. -/
theorem small_spectator (hp : p < 2^16) (f : Slot → Y → ℝ) :
    |∑ z, restrictW P (queryEq Q) z * ∏ v, f v (z v)| ≤ ClosedClique.spectatorPrice q *
      ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  have eqw (z : Slot → Y) : restrictW P (queryEq Q) z = restrictW P (symQueryEq Q) z := by
    unfold restrictW
    by_cases hz : (P).weight z = 0
    · simp only [hz,ite_self]
    · simp only [small_agreement blockOf q hp z hz]
  simp_rw [eqw]
  have omega : eventMass P (symQueryEq Q) ≠ 0 := by
    rw [←cliqueDeletion_ω blockOf q,ClosedClique.physical_small_mass blockOf q hp]
    positivity
  have mass : (D).ω * (D).κ.expect (fun z => ∏ v, f v (z v)) =
      ∑ z, restrictW P (symQueryEq Q) z * ∏ v, f v (z v) := by
    rw [cliqueDeletion_ω]
    dsimp only [cliqueDeletion,ofEvent]
    rw [kappa_expect P (symQueryEq Q) omega,← sum_restrictW_mul,mul_div_cancel₀ _ omega]
  rw [←mass]
  exact ClosedClique.physical_spectator_price blockOf q f

theorem spectator_price (f : Slot → Y → ℝ) :
    |∑ z, restrictW P (queryEq Q) z * ∏ v, f v (z v)| ≤ ClosedClique.spectatorPrice q *
      ∏ v, (FiniteLaw.uniform Y).lpNorm (72/params.densityExponent) (f v) := by
  by_cases hp : p < 2^16
  · exact small_spectator blockOf q hp f
  · rw [ClosedClique.spectatorPrice,ite_eq_right hp]
    exact (large_spectator blockOf q (le_of_not_gt hp) f).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (prod_nonneg fun v _ => FiniteLaw.lpNorm_nonneg _ _ _))

end Sarkozy.RecordInduction.PaperClique
