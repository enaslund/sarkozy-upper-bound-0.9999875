module

public import Supplement.PhysicalUpperLineEdgePaley
public import Supplement.PhysicalUpperLineEdgeAngle

/-! The half-price applies to both orientations of the observable form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge
open Sarkozy.Recentering Sarkozy.NormBoundsPaper
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

theorem cross_sum {a b c d M N k : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hM : 0≤M) (hN : 0≤N) (hk : 0≤k)
    (e : a^2+b^2≤k*M^2) (f : c^2+d^2≤k*N^2) :
    a*d+b*c ≤ k*M*N := by
  have h := mul_le_mul e f (add_nonneg (sq_nonneg c) (sq_nonneg d)) (mul_nonneg hk (sq_nonneg M))
  apply (sq_le_sq₀ (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)) (mul_nonneg (mul_nonneg hk hM) hN)).mp
  nlinarith only [h,sq_nonneg (a*c-b*d)]

theorem signed (m : FiniteLaw X) (s t : X → ZMod p) (hs : UniformAt m s) (ht : UniformAt m t)
    {κ : ℝ} (hk : 0≤κ) (angle : CoordinateAngle m s t κ) (h3 : p%4=3)
    (f g : X → ℝ) (hf : m.expect f=0) (hg : m.expect g=0) :
    let P := law m s t ht (by omega)
    let a := P.expect fun z => f z.1*g z.2
    let b := P.expect fun z => g z.1*f z.2
    let H := (rho p*(1+κ)/2)*nrm m f*nrm m g
    |(a+b)/2|≤H ∧ |(a-b)/2|≤H := by
  dsimp only
  have a := ordered m s t ht h3 f g hg
  have b := ordered m s t ht h3 g f hf
  have c := cross_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (show 0≤1+κ by linarith)
    (component_squares m s t hs ht hk angle f hf) (component_squares m s t hs ht hk angle g hg)
  have cr := mul_le_mul_of_nonneg_left c (show 0≤rho p from Real.sqrt_nonneg _)
  simp only [nrm] at a b ⊢
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith only [(abs_add_le ..).trans (add_le_add a b),cr]
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith only [(abs_sub ..).trans (add_le_add a b),cr]

theorem sharp_radius {p : ℕ} (hp : 2^47≤p) :
    rho p*(1+Nine.Soft.Stars.Frame.single p)/2 ≤ (50001/100000)*SpectralC.rp p := by
  obtain ⟨hr,hr'⟩ := Nine.Soft.Stars.Frame.radius hp
  have hs := Nine.Soft.Stars.Frame.single_tenth hp
  have hq : (p:ℝ)⁻¹ ≤ (1/8000000:ℝ)^2 := by
    rw [←SpectralD.rp_sq]
    exact pow_le_pow_left₀ hr hr' 2
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have eq : rho p=Real.sqrt ((p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) := by
    unfold rho
    congr 1
    field_simp
  have hρ : rho p ≤ (100001/100000)*SpectralC.rp p := by
    rw [eq,←SpectralD.rp_sq]
    apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hr,(div_le_iff₀ (sq_pos_of_pos (by linarith [SpectralD.rp_sq (p:=p)]))).mpr ?_⟩
    have hq' := hq
    rw [←SpectralD.rp_sq] at hq'
    have h1 : 1+SpectralC.rp p^2 ≤ 1000001/1000000 := by linarith
    have h2 : (999999/1000000:ℝ)≤1-SpectralC.rp p^2 := by linarith
    have a := mul_le_mul_of_nonneg_left h1 (sq_nonneg (SpectralC.rp p))
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤999999/1000000) h2 2)
      (sq_nonneg ((100001/100000)*SpectralC.rp p))
    nlinarith only [a,b,sq_nonneg (SpectralC.rp p)]
  have cap : 1+Nine.Soft.Stars.Frame.single p≤1000001/1000000 := by linarith
  have h := mul_le_mul hρ cap (by unfold Nine.Soft.Stars.Frame.single; positivity) (mul_nonneg (by norm_num) hr)
  linarith

end Sarkozy.RecordInduction.UpperRepair.LineEdge
