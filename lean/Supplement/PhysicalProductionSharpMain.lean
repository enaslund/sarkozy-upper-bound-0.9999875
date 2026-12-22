module

public import Supplement.PhysicalProductionSharpLarge

/-! The square-conductor price of each unreduced signed term, with the native sharp price
on an aligned matching correction and the ordinary variation price on the other tag. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.BlockFrame Sarkozy.TheoremC Sarkozy.Structured Sarkozy.EnvelopeInputs
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.DensityChain Sarkozy.DensityChain2
  Sarkozy.Comparison Sarkozy.FourierArithmetic Sarkozy.Functional

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)]
  {p : ∀ L, J L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]
  (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)

theorem sharp_local_selected_price (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b)
    (f : BlockAtom Bk J L → Bool) (σ : ∀ b, Option (D.FS.Ib L b)) (t : D.FS.Tag)
    (b : BlockAtom Bk J L) (x : HPiece D L b) (hc : hpieceCoef D L f σ t b x ≠ 0)
    {r u : ℝ} (hr : r ≤ TheoremCBlock.selectionFactor a p D.S.selPre L b)
    (hprice : mass (Q b)*r ≤ u) :
    hpieceW D L Q b x * (if hpieceIsMu D L b x = false then r else 1) ≤
      hpieceG D L b x * (if f b then u else 1) := by
  rcases x with (_|k) | (⟨k,_|w⟩|_)
  · have hf : f b = false := by
      by_contra h
      simp [hpieceCoef,h] at hc
    simp [hpieceW,hpieceG,hpieceIsMu,hf]
  · have hf : f b = false := by
      by_contra h
      simp [hpieceCoef,h] at hc
    simpa only [hpieceW,hpieceG,hpieceIsMu,hf,↓reduceIte,Bool.false_eq_true,mul_one] using
      mul_le_mul_of_nonneg_left hr (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.GB.κu_pos L b k).1)
  · have hf : f b = false := by
      by_contra h
      simp [hpieceCoef,h] at hc
    simpa only [hpieceW,hpieceG,hpieceIsMu,hf,↓reduceIte,Bool.false_eq_true,mul_one,TheoremCBlock.FirstStage.dprice,sharpPrice] using
      mul_le_mul_of_nonneg_left hr (mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b k).1)
        (D.FS.dconst_nonneg L b k))
  · have hf : f b = false := by
      by_contra h
      simp [hpieceCoef,h] at hc
    cases w
    · simpa only [hpieceW,hpieceG,hpieceIsMu,hf,↓reduceIte,Bool.false_eq_true,mul_one] using
        mul_le_mul_of_nonneg_left hr (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b k).1)
    · simpa only [hpieceW,hpieceG,hpieceIsMu,hf,↓reduceIte,Bool.false_eq_true,mul_one] using
        mul_le_mul_of_nonneg_left hr (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ'_pos L b k).1)
  · have hf : f b = true := by
      by_contra h
      simp [hpieceCoef,h] at hc
    simpa only [hpieceW,hpieceG,hpieceIsMu,hf,↓reduceIte,one_mul] using hprice

theorem sharp_selected_price (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b) (hQ : ∀ b, IsNonneg (Q b))
    (f : BlockAtom Bk J L → Bool) (σ : ∀ b, Option (D.FS.Ib L b)) (t : D.FS.Tag)
    (φ : ∀ b, HPiece D L b) (hφ : ∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0)
    (hpair : Pairwise fun i j => (crtModuli m₀ blk p L i).Coprime (crtModuli m₀ blk p L j))
    (u : BlockAtom Bk J L → ℝ) (hsel : ∀ b, ((leastSquare (crtModuli m₀ blk p L b) : ℕ) : ℝ)^a ≤
      TheoremCBlock.selectionFactor a p D.S.selPre L b)
    (hprice : ∀ b, mass (Q b)*((leastSquare (crtModuli m₀ blk p L b) : ℕ) : ℝ)^a ≤ u b) :
    (∏ b, hpieceW D L Q b (φ b)) * ((stepR (crtModuli m₀ blk p L) (hTermAtoms D L φ) 1 : ℕ):ℝ)^a ≤
      (∏ b, hpieceG D L b (φ b)) * ∏ b, (if f b then u b else 1) := by
  rw [stepR_rpow_eq_prod_coprime _ hpair,hTermAtoms,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ _ fun b _ => sharp_local_selected_price D L Q f σ t b (φ b) (hφ b) (hsel b) (hprice b)
  intro b _
  apply mul_nonneg (hpieceW_nonneg D L Q hQ b (φ b))
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact zero_le_one

/-- Every choice involving a first-stage difference must select a nonreference atom. -/
theorem sharp_choice_nonempty (f : BlockAtom Bk J L → Bool) (σ : ∀ b, Option (D.FS.Ib L b))
    (hσ : σ ≠ fun _ => none) (t : D.FS.Tag) (φ : ∀ b, HPiece D L b)
    (hφ : ∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) : (hTermAtoms D L φ).Nonempty := by
  classical
  by_contra h
  apply hσ
  funext b
  have hm := eq_mu_of_not_mem_hTermAtoms D L φ b (fun hb => h ⟨b,hb⟩)
  have hc := hφ b
  rw [hm] at hc
  by_contra hnone
  simp [hpieceCoef,hnone] at hc

end Sarkozy.RecordInduction.Production
