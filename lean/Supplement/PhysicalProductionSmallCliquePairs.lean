module

public import Supplement.PhysicalProductionSmallCliqueDigit
public import Sarkozy.Cuts.RestrictionInj
public import Supplement.PhysicalSmallCliqueDraw

/-! Pairing all 72 slots on distinct surviving chambers gives a unit moment on the normalized
small-prime deletion. The two draws in each pair share their clique data. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.DensityMoments Sarkozy.CliqueCopies Sarkozy.MainTarget Sarkozy.CancellationSteps

/-- The pairs of copied slots, obtained by matching chambers 0,1,2 with 3,4,5. -/
abbrev ChamberPairs := Fin 3 × Chamber × Layer

def chamberPairSlot (k : ChamberPairs) (b : Bool) : Slot :=
  (((k.1.val + if b then 3 else 0 : ℕ) : Chamber),k.2)

noncomputable def chamberBaseEquiv : (Fin 3 × Bool) ≃ Chamber :=
  Equiv.ofBijective (fun k => ((k.1.val + if k.2 then 3 else 0 : ℕ) : Chamber)) (by decide)

noncomputable def chamberPairEquiv : (ChamberPairs × Bool) ≃ Slot where
  toFun k := chamberPairSlot k.1 k.2
  invFun v := (((chamberBaseEquiv.symm v.1).1,v.2),(chamberBaseEquiv.symm v.1).2)
  left_inv := by
    rintro ⟨⟨k,v⟩,b⟩
    change (((chamberBaseEquiv.symm (chamberBaseEquiv (k,b))).1,v),(chamberBaseEquiv.symm (chamberBaseEquiv (k,b))).2) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨c,v⟩
    change (chamberBaseEquiv (chamberBaseEquiv.symm c),v) = _
    rw [Equiv.apply_symm_apply]

theorem chamberPairs_card : Fintype.card ChamberPairs = 36 := by decide

/-- One actual fair draw at each of two distinct coordinates, still in the same clique. -/
theorem small_draw_pair {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16)
    {T : Type*} [Fintype T] [DecidableEq T] {s t : T} (hst : s ≠ t)
    (f g : Digit p → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (drawLaw (digitPairLaw p) (pairB p) (pairA p) T).expect (fun z => f (z s)*g (z t)) ≤
      (FiniteLaw.uniform (Digit p)).lpNorm (2/params.densityExponent) f *
      (FiniteLaw.uniform (Digit p)).lpNorm (2/params.densityExponent) g := by
  let μ := digitPairLaw p
  let A := pairAvg (pairB p) (pairA p)
  rw [expect_drawLaw]
  have he ω : (coins T).expect (fun c => f (label (pairB p) (pairA p) ω (c s)) *
      g (label (pairB p) (pairA p) ω (c t))) = A ω f * A ω g :=
    Cuts.expect_pi_pair (fun _ : T => coin) hst (fun c => f (label (pairB p) (pairA p) ω c)) (fun c => g (label (pairB p) (pairA p) ω c))
  rw [μ.expect_congr he]
  have hs := μ.abs_expect_mul_le (fun ω => A ω f) (fun ω => A ω g)
  refine (le_abs_self _).trans (hs.trans ?_)
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) ((FiniteLaw.uniform (Digit p)).lpNorm_nonneg _ _)
  · exact (Real.sqrt_le_sqrt (small_digit_second_moment p h2 h3 ht f hf)).trans_eq
      (Real.sqrt_sq ((FiniteLaw.uniform (Digit p)).lpNorm_nonneg _ _))
  · exact (Real.sqrt_le_sqrt (small_digit_second_moment p h2 h3 ht g hg)).trans_eq
      (Real.sqrt_sq ((FiniteLaw.uniform (Digit p)).lpNorm_nonneg _ _))

/-- Thirty-six successive two-draw bounds on one digit give the 72-slot moment, regardless of
dependencies between different pairs. -/
theorem small_digit_copy {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16)
    {T : Type*} [Fintype T] [DecidableEq T] (σ : Slot → T)
    (hσ : ∀ k : ChamberPairs, σ (chamberPairSlot k true) ≠ σ (chamberPairSlot k false)) :
    MixedLpBound (copyLaw (digitPairLaw p) (pairB p) (pairA p) σ) (72/params.densityExponent) 1 := by
  classical
  let U := FiniteLaw.uniform (Digit p)
  let μ := drawLaw (digitPairLaw p) (pairB p) (pairA p) T
  let r := 2/params.densityExponent
  have hR : 0 < 72/params.densityExponent := by norm_num [params]
  apply mixedLpBound_of_normalized _ hR
  intro f hf hn
  let G := fun k (z : T → Digit p) =>
    f (chamberPairSlot k true) (z (σ (chamberPairSlot k true))) *
      f (chamberPairSlot k false) (z (σ (chamberPairSlot k false)))
  have hG (k z) : 0 ≤ G k z := mul_nonneg (hf ..) (hf ..)
  have hK (v : Slot) : U.lpNorm r (fun x => f v x ^ (36:ℝ)) = 1 := by
    have h := U.moment_eq_one_of_lpNorm_eq_one hR.ne' (hn v)
    unfold FiniteLaw.lpNorm
    rw [U.moment_rpow_of_nonneg r 36 (hf v),show 36*r = 72/params.densityExponent by dsimp only [r]; ring,h,Real.one_rpow]
  have hm k : μ.expect (fun z => G k z ^ (36:ℝ)) ≤ 1 := by
    have h := small_draw_pair h2 h3 ht (hσ k)
      (fun x => f (chamberPairSlot k true) x ^ (36:ℝ))
      (fun x => f (chamberPairSlot k false) x ^ (36:ℝ))
      (fun x => Real.rpow_nonneg (hf ..) _) (fun x => Real.rpow_nonneg (hf ..) _)
    rw [hK,hK,one_mul] at h
    simpa only [G,Real.mul_rpow (hf _ _) (hf _ _)] using h
  have hh := μ.expect_prod_le_one_of_moments (fun _ : ChamberPairs => (36:ℝ)) (fun _ => by norm_num)
    (by rw [sum_const,card_univ,chamberPairs_card]; norm_num) G hG hm
  rw [copyLaw,FiniteLaw.expect_map]
  refine le_of_eq_of_le (μ.expect_congr fun z => ?_) hh
  change (∏ v, f v (z (σ v))) = ∏ k, G k z
  rw [← Equiv.prod_comp chamberPairEquiv (fun v => f v (z (σ v)))]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun k _ => Fintype.prod_bool _

/-- Tensoring the paired-digit estimate, followed by the common affine map, proves the unit
mixed moment on the physical prime-power alphabet. -/
theorem small_clique_copy {p : ℕ} [Fact p.Prime] (ℓ : ℕ) (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16)
    {T : Type*} [Fintype T] [DecidableEq T] (σ : Slot → T)
    (hσ : ∀ k : ChamberPairs, σ (chamberPairSlot k true) ≠ σ (chamberPairSlot k false)) :
    MixedLpBound (cliqueCopyLaw p ℓ σ) (72/params.densityExponent) 1 := by
  let R := 72/params.densityExponent
  have hR : 0 < R := by norm_num [R,params]
  have hM := (clique_copies_tensor (fun _ : Fin ℓ => copyLaw (digitPairLaw p) (pairB p) (pairA p) σ)
    hR (fun _ => small_digit_copy h2 h3 ht σ hσ)).map_equiv (digitEquiv p ℓ)
  intro f
  rw [expect_cliqueCopyLaw_prod,one_mul]
  rw [← FiniteLaw.uniform_product (X := CliqueData p ℓ) (Y := (unitSquares p ℓ) × ZMod (p^(2*ℓ))),
    FiniteLaw.expect_product,DensityMoments.expect_comm]
  refine (FiniteLaw.abs_expect_le _ _).trans (FiniteLaw.expect_le_const _ fun sc => ?_)
  have h := hM (fun v y => f v (affineEquiv p ℓ sc.1 sc.2 y))
  have he := expect_tensor_copy p ℓ σ (fun v y => f v (affineEquiv p ℓ sc.1 sc.2 y))
  beta_reduce at he
  rw [he,one_mul] at h
  have hn (v) : (FiniteLaw.uniform (ZMod (p^(2*ℓ)))).lpNorm R (fun y => f v (affineEquiv p ℓ sc.1 sc.2 y)) =
      (FiniteLaw.uniform _).lpNorm R (f v) := uniform_lpNorm_comp_equiv _ _ _
  simp only [hn] at h
  exact h

/-- The normalized physically deleted law on small primes has the unit mixed moment at θ. -/
theorem physical_small_copy_moment {p : ℕ} [Fact p.Prime] (ℓ : ℕ) (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16) :
    MixedLpBound (cliqueCopyLaw p ℓ ClosedClique.smallDraw) (72/params.densityExponent) 1 := by
  apply small_clique_copy ℓ h2 h3 ht
  intro k
  rcases k with ⟨a,z⟩
  have distinct : ∀ a : Fin 3,
      (if ((a.val+3 : ℕ) : Chamber) = 2 then 0 else ((a.val+3 : ℕ) : Chamber)) ≠
        (if (a.val : Chamber) = 2 then 0 else (a.val : Chamber)) := by decide
  exact distinct a

end Sarkozy.RecordInduction.Production
