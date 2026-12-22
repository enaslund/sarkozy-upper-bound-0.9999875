module

public import Supplement.SelectedMiddleL20SchurDiagonal

/-! Eliminate the leading positive direction and diagonalize the remaining scalar 2×2 majorant. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open PrivatePin (Full fullLaw)

noncomputable def twoBlock (G D b : ℝ) := (G+D+Real.sqrt ((G-D)^2+4*b^2))/2

/-- The exact two-dimensional majorant removes the need for a separate G>D premise. -/
theorem two_block (G D b x y : ℝ) :
    G*x^2+2*b*x*y+D*y^2≤twoBlock G D b*(x^2+y^2) := by
  let s := Real.sqrt ((G-D)^2+4*b^2)
  have hsq : s^2=(G-D)^2+4*b^2 := Real.sq_sqrt (by positivity)
  have h : ((G-D)*(x^2-y^2)+4*b*x*y)^2≤(s*(x^2+y^2))^2 := by
    rw [mul_pow,hsq]
    nlinarith only [sq_nonneg (2*b*(x^2-y^2)-2*(G-D)*x*y)]
  have hc := (abs_le_of_sq_le_sq' h (by dsimp [s]; positivity)).2
  change _≤((G+D+s)/2)*_
  nlinarith only [hc]

/-- The manuscript's rational Schur price majorizes the exact eigenvalue when G>D. -/
theorem twoBlock_le_div {G D b : ℝ} (h : D<G) : twoBlock G D b≤G+b^2/(G-D) := by
  let d := G-D
  have hd : 0<d := sub_pos.mpr h
  have h0 : 0≤d+2*b^2/d := by positivity
  have hsq : d^2+4*b^2≤(d+2*b^2/d)^2 := by
    have e : (d+2*b^2/d)^2-(d^2+4*b^2)=(2*b^2/d)^2 := by field_simp; ring
    linarith only [e,sq_nonneg (2*b^2/d)]
  have hroot := (Real.sqrt_le_iff.mpr ⟨h0,hsq⟩)
  change (G+D+Real.sqrt (d^2+4*b^2))/2≤G+b^2/d
  rw [show 2*b^2/d=2*(b^2/d) by ring] at hroot
  dsimp only [d] at *
  linarith only [hroot]

private theorem positive_step {a b x y : ℝ} (ha : 0<a) :
    -(b^2/a)*y^2≤a*x^2-2*b*x*y := by
  have h := div_nonneg (sq_nonneg (a*x-b*y)) ha.le
  have e : (a*x-b*y)^2/a=a*x^2-2*b*x*y+b^2/a*y^2 := by field_simp; ring
  rw [e] at h; linarith

noncomputable def leadingMargin (p : ℕ) := aMinus p^2-bPrice p

theorem leading_positive {p : ℕ} (hp : 2^24≤p) : 0<leadingMargin p := by
  have hP : (16777216:ℝ)≤p := by exact_mod_cast hp
  have hS : (4096:ℝ)≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hp)
  have hq : (p:ℝ)⁻¹≤(16777216:ℝ)⁻¹ := inv_anti₀ (by norm_num) hP
  have hr : (Real.sqrt p)⁻¹≤(4096:ℝ)⁻¹ := inv_anti₀ (by norm_num) hS
  have hη : eta p≤1/100 := by unfold eta; rw [div_eq_mul_inv,div_eq_mul_inv]; linarith
  have e1 : (98/100:ℝ)≤1-eta p := by linarith
  have e2 : (98/100:ℝ)≤1-eta p-16*(p:ℝ)⁻¹ := by linarith
  have ha : (98/100:ℝ)^2≤aMinus p := by rw [sq]; exact mul_le_mul e1 e2 (by norm_num) (by linarith)
  have hB : bPrice p≤1/100 := by
    unfold bPrice
    have hη0 : 0≤eta p := by unfold eta; positivity
    calc _ ≤ 64*(16777216:ℝ)⁻¹*(2+1/100) := by gcongr
         _ ≤ _ := by norm_num
  unfold leadingMargin
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(98/100)^2) ha 2,hB]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def price (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (c : ℝ) :=
  bPrice p^2/leadingMargin p+twoBlock (aNorm p*c+alpha p) (c^2+bPrice p) (bPrice p)

/-- A passage from the smaller centered rectangle to the complete softened chamber minus B. -/
theorem lower (h3 : p%4=3) (hp : 2^24≤p) (w : Target.Weil) (ao : Target.AhlgrenOno)
    {c : ℝ} (hc : 0≤c) (hRc : RectangleBound p c) (F : Full p→ℝ) :
    -(price p c)*nrm (fullLaw p) F^2≤kernelForm (fullLaw p) (fullLaw p) constantPinKernel F F := by
  let ν := fullLaw p
  let a := aMinus p
  let σ := aNorm p
  let b := bPrice p
  let A := alpha p
  let nS := nrm ν (S F)
  let nP := nrm ν (P F)
  let nH := nrm ν (H F)
  let nT := nrm ν (P F+H F)
  let G := σ*c+A
  let D := c^2+b
  let W := twoBlock G D b
  let E := b^2/leadingMargin p
  have hσ := (aMinus_pos (by omega : 1024≤p)).trans_le (aNorm_lower h3 (by omega) w)
  have hNP : nT^2=nP^2+nH^2 := norm_PH hσ.ne' F
  have hNS : nrm ν F^2=nS^2+nT^2 := norm_S_PH hσ.ne' F
  have hS := soft_lower h3 (by omega) w hc hRc F
  have hB := pins_upper h3 (by omega) w ao F
  change a^2*nS^2-σ*c*nP^2-c^2*nH^2≤_ at hS
  change _≤(b*nS^2+2*b*nS*nT)+(A*nP^2+2*b*nP*nH+b*nH^2) at hB
  have hT := two_block G D b nP nH
  change G*nP^2+2*b*nP*nH+D*nH^2≤W*(nP^2+nH^2) at hT
  rw [←hNP] at hT
  have hE := positive_step (a:=leadingMargin p) (b:=b) (x:=nS) (y:=nT) (leading_positive hp)
  change -E*nT^2≤(a^2-b)*nS^2-2*b*nS*nT at hE
  have hE0 : 0≤E := div_nonneg (sq_nonneg _) (leading_positive hp).le
  have hA : 0≤A := by
    unfold A alpha
    have h0 : 0≤aOne p := by unfold aOne; positivity
    have hm := le_trans h0 (le_max_right (aZero p) (aOne p))
    unfold crossPrice constantPrice eta SpectralC.rp; positivity
  have hb : 0≤b := by unfold b bPrice eta; positivity
  have hW : 0≤W := by unfold W twoBlock G D; positivity [hσ.le]
  have he := mul_nonneg (add_nonneg hE0 hW) (sq_nonneg nS)
  rw [funext (fun x => funext (soft_minus_B x)),L20Cap.kernelForm_sub_kernel]
  change -(E+W)*nrm ν F^2≤_
  rw [hNS]
  dsimp only [G,D] at hT
  nlinarith only [hE,hS,hB,hT,he]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
