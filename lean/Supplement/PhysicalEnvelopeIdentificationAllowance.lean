module

public import Supplement.PhysicalEnvelopeIdentificationAtom

/-! Summation of the proved clique spectator prices on the actual prefix
coordinates, with their physical conductor factors at the published decay. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ClosedClique
open Finset Sarkozy.CliqueDeletion Sarkozy.DensityMoments Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget

noncomputable def spectatorPrice (q : PrefixCoord) : ℝ :=
  if q.1.1 < 2^16 then (1/(2:ℝ)^digitPairs) * ((q.1.1:ℝ)^(2*digitPairs))^(params.densityExponent-1)
  else 12/(2:ℝ)^digitPairs

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B)

/-- For both ranges the physical exceptional record has the indicated single
spectator cost at the exponent in the published density induction. -/
theorem physical_spectator_price (q : PrefixCoord)
    (f : Slot → AtomLabel paperM0 (paperAtomMap blockOf) (.inl q) → ℝ) :
    |(cliqueDeletion blockOf q).ω * (cliqueDeletion blockOf q).κ.expect (fun z => ∏ v, f v (z v))| ≤
      spectatorPrice q * ∏ v, (FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v) := by
  by_cases hp : q.1.1 < 2^16
  · simpa only [spectatorPrice,ite_eq_left hp,Nat.cast_pow] using physical_small_spectator blockOf q hp f
  · simpa only [spectatorPrice,ite_eq_right hp] using physical_spectator blockOf q (le_of_not_gt hp) f

/-- The diagonal envelope weighted by the physical deletion mass obeys
the same price on either side of the cutoff. -/
theorem physical_diagonal_price (q : PrefixCoord)
    (f : Slot → AtomLabel paperM0 (paperAtomMap blockOf) (.inl q) → ℝ) :
    |(cliqueDeletion blockOf q).ω * (cliqueDeletion blockOf q).env (fun z => ∏ v, f v (z v))| ≤
      spectatorPrice q * ∏ v, (FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v) := by
  rw [abs_mul,abs_of_nonneg (cliqueDeletion blockOf q).ω_nonneg]
  by_cases hp : q.1.1 < 2^16
  · rw [spectatorPrice,ite_eq_left hp,physical_small_mass blockOf q hp,mul_assoc]
    have h := physical_small_diagonal blockOf q f
    simp only [Nat.cast_pow] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [spectatorPrice,ite_eq_right hp]
    exact mul_le_mul (cliqueDeletion_ω_le blockOf q) (physical_diagonal blockOf q (le_of_not_gt hp) f)
      (abs_nonneg _) (by positivity)

theorem prefix_conductor (q : PrefixCoord) : paperSelAt (paperAtomMap blockOf) decay (.inl q) =
    ((q.1.1 : ℝ)^(2*digitPairs))^decay := by
  rw [paperSelAt_eq]
  unfold blockSel
  rw [Fintype.prod_eq_single (prefixPoint blockOf q) (fun j hj => absurd (prefixPoint_unique blockOf q j) hj)]
  have hep : paperEP q.1 = 2*digitPairs := by simp only [paperEP,q.2,↓reduceIte,prefixExponent]
  have hne : paperEP q.1 ≠ 1 := by rw [hep]; decide
  unfold coordSel
  change (if paperEP q.1 = 1 then _ else _) = _
  rw [ite_eq_right hne,show (prefixPoint blockOf q).1 = q.1 from rfl,hep,← Real.rpow_natCast (q.1.1 : ℝ) (2*digitPairs),← Real.rpow_mul (Nat.cast_nonneg _)]
  rfl

/-- The price sum is over `PrefixCoord` itself and includes the same
`paperSelAt` used for this atom by the physical comparison. -/
theorem physical_spectator_allowance :
    ∑ q : PrefixCoord, spectatorPrice q * paperSelAt (paperAtomMap blockOf) decay (.inl q) < 2 * 10 ^ (-13 : ℤ) := by
  let n := fun q : PrefixCoord => q.1.1
  let S := (univ : Finset PrefixCoord).filter (fun q => n q < 2^16)
  let L := (univ : Finset PrefixCoord).filter (fun q => ¬ n q < 2^16)
  have hinj : Function.Injective n := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hs : S.image n ⊆ range (2^16) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (mem_filter.mp hq).2
  have hl : L.image n ⊆ range (2^512) := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (paperJ0_lt_P4 q.1)
  have hθ : 1 ≤ params.densityExponent := by norm_num [params]
  have hsmall := small_prime_sum_le (m:=digitPairs) decay_pos.le hθ _ hs
  have hlarge := large_prime_sum_le (m:=digitPairs) decay_pos.le _ hl
  rw [sum_image (fun x _ y _ h => hinj h)] at hsmall hlarge
  have he : (2:ℝ)^(-(digitPairs:ℝ)) = 1/2^digitPairs := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div]
  rw [he] at hsmall hlarge
  have hb := prefix_allowance_bound (a:=decay) (θ:=params.densityExponent) (by norm_num [decay]) (by norm_num [params])
  refine lt_of_le_of_lt ?_ (hb.1.trans_lt hb.2.1)
  rw [← sum_filter_add_sum_filter_not (univ : Finset PrefixCoord) (fun q => n q < 2^16)]
  have hm : (digitPairs:ℝ) = 8192 := by norm_num [digitPairs]
  simp only [Nat.cast_ofNat,hm,show (2:ℝ)*16=32 by norm_num] at hsmall
  simp only [Nat.cast_ofNat,hm,show (2:ℝ)*512=1024 by norm_num] at hlarge
  refine add_le_add (le_trans ?_ hsmall) (le_trans ?_ hlarge)
  · refine sum_le_sum fun q hq => ?_
    rw [spectatorPrice,ite_eq_left (mem_filter.mp hq).2,prefix_conductor]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · refine sum_le_sum fun q hq => ?_
    rw [spectatorPrice,ite_eq_right (mem_filter.mp hq).2,prefix_conductor]
    change 12/(2:ℝ)^digitPairs * _ ≤ 12 * (1/(2:ℝ)^digitPairs) * _
    rw [div_eq_mul_inv,one_div]

end Sarkozy.RecordInduction.ClosedClique
