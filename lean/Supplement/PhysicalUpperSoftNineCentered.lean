module

public import Supplement.PhysicalUpperSoftNineFullStars
public import Supplement.PhysicalUpperSoftNineNormalized

/-! Centered bilinear bounds at the separate published channel prices.
These control the old law and the uncorrected softened law before change of marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Labellings Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Extraction Sarkozy.Cuts Sarkozy.Recentering Sarkozy.UpperComparison

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
noncomputable def centeredPrice (p : ℕ) (k : Fin 3) (lead : ℝ) (n : ℕ) (prices : ℚ × ℚ × ℚ) : ℝ :=
  (rp p*lead*(1+(Frame.frameSlope k:ℝ)*rp p)+n/p)/(1-massError p prices n)

private theorem centered_bound (hp : 2^47≤p) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (D : Coeff) (prices : ℚ × ℚ × ℚ) (n : ℕ) {lead : ℝ} (hlead : 0≤lead) {f g : (I → ZMod p) → ℝ}
    (hf : (halfLaw hn).expect f=0)
    (den : 0<1-massError p prices n) (mass : 1-massError p prices n ≤ kmass (halfLaw hn) (channelH D))
    (star : |kernelForm (halfLaw hn) (halfLaw hn) (softStarPart (realCoeff D)) f g| ≤
      rp p*lead*(1+(Frame.frameSlope k:ℝ)*rp p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g)
    (err : |kernelForm (halfLaw hn) (halfLaw hn) (rest D) f g| ≤ (n/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g) :
    |kernelForm (halfLaw hn) (halfLaw hn) (fun x y => channelH D x y/kmass (halfLaw hn) (channelH D)) f g| ≤
      centeredPrice p k lead n prices*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ := halfLaw hn
  let z := kmass μ (channelH D)
  let c := rp p*lead*(1+(Frame.frameSlope k:ℝ)*rp p)
  have eq : channelH (p:=p) D=fun x y => 1+softStarPart (realCoeff D) x y+rest D x y := by
    funext x y
    exact (raw_expansion D x y).trans (by unfold rest; ring)
  have form : kernelForm μ μ (channelH D) f g=kernelForm μ μ (softStarPart (realCoeff D)) f g+kernelForm μ μ (rest D) f g := by
    rw [eq,PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.Layer.kernelForm_add_kernel,
      PositiveRoots.Layer.kernelForm_const_one,hf,zero_mul,zero_add]
  have b := (abs_add_le ..).trans (add_le_add star err)
  have num : |kernelForm μ μ (channelH D) f g| ≤ (c+n/p)*nrm μ f*nrm μ g := by
    rw [form]
    exact b.trans_eq (by dsimp [c,μ]; ring)
  rw [PositiveRoots.Layer.kernelForm_div_const,abs_div,abs_of_pos (den.trans_le mass)]
  have r := (Frame.radius hp).1
  have hc : 0≤c := by dsimp [c]; positivity
  have nn : 0≤(c+n/p)*nrm μ f*nrm μ g := mul_nonneg (mul_nonneg (add_nonneg hc (by positivity)) (nrm_nonneg ..)) (nrm_nonneg ..)
  apply ((div_le_div_of_nonneg_right num (den.trans_le mass).le).trans (div_le_div_of_nonneg_left nn den mass)).trans_eq
  unfold centeredPrice
  dsimp only [c,μ]
  ring

theorem physical_centered_prices (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let H₀ := channelH (p:=p) (old k)
    let H₁ := channelH (p:=p) (new φ)
    |kernelForm μ μ (fun x y => H₀ x y/kmass μ H₀) f g| ≤ centeredPrice p k 4 (oldRestPrice k) (oldTraceTable k)*nrm μ f*nrm μ g ∧
    |kernelForm μ μ (fun x y => H₁ x y/kmass μ H₁) f g| ≤ centeredPrice p k (4+(cap k false:ℝ)+(cap k true:ℝ)) (newRestPrice k) (newTraceTable k)*nrm μ f*nrm μ g := by
  obtain ⟨n₀,n₁⟩ := physical_normalized_bounds hp h3 w h4 hn φ hc
  obtain ⟨s₀,s₁⟩ := physical_full_star_forms hp h3 w hn φ hc f g hf hg
  obtain ⟨r₀,r₁⟩ := physical_rest_prices hp h3 w h4 hn φ hc f g
  have e₀ := channel_errors hp k false
  have e₁ := channel_errors hp k true
  change massError p (oldTraceTable k) (oldRestPrice k)≤1/500000 at e₀
  change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at e₁
  have a : 0≤(cap k false:ℝ) := by exact_mod_cast (cap_pos k false).le
  have b : 0≤(cap k true:ℝ) := by exact_mod_cast (cap_pos k true).le
  exact ⟨centered_bound hp hn (old k) (oldTraceTable k) (oldRestPrice k) (by norm_num) hf (by linarith only [e₀]) n₀.1 s₀ r₀,
    centered_bound hp hn (new φ) (newTraceTable k) (newRestPrice k) (by linarith only [a,b]) hf (by linarith only [e₁]) n₁.1 s₁ r₁⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
