module

public import Supplement.PhysicalUpperSoftNineCertifiedStars
public import Supplement.PhysicalUpperSoftNineOldNorm
public import Sarkozy.SpectralD.StarMatrixReal

/-! Centered operator prices of the old and new stars on the shared
physical frame. The proof uses the old norm 4 and both signed differences. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.Cuts Sarkozy.Recentering
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem old_out {N : Coeff} {S : Finset I} (hs : S∈supports I) (out : S∉dictionary (old k) N) (i : I) :
    softL (realCoeff (old k)) i S=0 ∧ softR (realCoeff (old k)) S i=0 := by
  have hr : (∏ j ∈ S,old k i j)=0 := by
    by_contra h; exact out (mem_filter.mpr ⟨hs,i,Or.inl h⟩)
  have hc : (∏ j ∈ S,old k j i)=0 := by
    by_contra h; exact out (mem_filter.mpr ⟨hs,i,Or.inr (Or.inr (Or.inl h))⟩)
  constructor
  · unfold softL realCoeff; exact_mod_cast hr
  · unfold softR realCoeff; exact_mod_cast hc

private theorem old_sparse (N : Coeff) :
    softStarPart (p:=p) (realCoeff (old k))=starPart (realCoeff (old k)) (softL (realCoeff (old k))) (softR (realCoeff (old k))) (dictionary (old k) N) :=
  funext fun x => funext fun y => starPart_subset _ _ _ (filter_subset ..)
    (fun i _ h h' => (old_out h h' i).1) (fun _ h h' i => (old_out h h' i).2) x y

private theorem old_sparse_norm (N : Coeff) :
    NormLe (matI (starM0 (softL (realCoeff (old k))) (softR (realCoeff (old k))) (dictionary (old k) N))
      (starM1 (realCoeff (old k)) (dictionary (old k) N))) 4 := by
  have he (a b : Feat I (dictionary (old k) N)) :
      softM (realCoeff (old k)) (includeKey (old k) N a) (includeKey (old k) N b)=
      matI (starM0 (softL (realCoeff (old k))) (softR (realCoeff (old k))) (dictionary (old k) N))
        (starM1 (realCoeff (old k)) (dictionary (old k) N)) a b := by cases a <;> cases b <;> rfl
  simpa only [he] using compressed_norm (includeKey (old k) N) (old_norm k)

private theorem old_form (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (g f : (I → ZMod p) → ℂ) :
    let μ := (halfLaw hn).weight
    let V := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    ‖bil μ (cent μ g) (softStarPart (realCoeff (old k))) (cent μ f)‖ ≤
       rp p*4*(1+(Frame.frameSlope k:ℝ)*rp p)*V g*V f := by
  dsimp only
  let d := dictionary (old k) (new φ)
  rw [old_sparse (new φ)]
  apply (starPart_norm_le (by omega : p≠2) h3 _ (halfLaw hn).nonneg (halfLaw hn).total (chart_affine hn) _ _ _ d
    (by norm_num : (0:ℝ)≤4) (Frame.gamma_nonneg d) (old_sparse_norm (new φ))
    (Frame.synthesis hn d (filter_subset ..) hp h3 w) g f).trans
  gcongr
  · exact mul_nonneg (Frame.radius hp).1 (by norm_num)
  · exact physical_gamma hp k φ hc

theorem physical_full_star_forms (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (g f : (I → ZMod p) → ℝ)
    (hg : (halfLaw hn).expect g=0) (hf : (halfLaw hn).expect f=0) :
    let μ := halfLaw hn
    let γ := 1+(Frame.frameSlope k:ℝ)*rp p
    |kernelForm μ μ (softStarPart (realCoeff (old k))) g f| ≤ rp p*4*γ*nrm μ g*nrm μ f ∧
    |kernelForm μ μ (softStarPart (realCoeff (new φ))) g f| ≤ rp p*(4+(cap k false:ℝ)+(cap k true:ℝ))*γ*nrm μ g*nrm μ f := by
  dsimp only
  let μ := halfLaw hn
  change μ.expect g=0 at hg
  change μ.expect f=0 at hf
  let c := fun t : (I → ZMod p) → ℝ => fun x => (t x:ℂ)
  let O := softStarPart (p:=p) (realCoeff (old k))
  let N := softStarPart (p:=p) (realCoeff (new φ))
  let Δ := difference (p:=p) (old k) (new φ)
  have centg : cent μ.weight (c g)=c g := by funext x; simp only [cent,c,muE_ofReal,hg,Complex.ofReal_zero,sub_zero]
  have centf : cent μ.weight (c f)=c f := by funext x; simp only [cent,c,muE_ofReal,hf,Complex.ofReal_zero,sub_zero]
  have V (t : (I → ZMod p) → ℝ) : Real.sqrt (∑ x,μ.weight x*‖c t x‖^2)=nrm μ t := by
    rw [show (∑ x,μ.weight x*‖c t x‖^2)=μ.expect (fun x => t x^2) from real_energy μ t]
    simp [nrm,Recentering.ip,pow_two]
  have ho := old_form hp h3 w hn φ hc (c g) (c f)
  obtain ⟨hs,ha⟩ := physical_star_prices hp h3 w hn φ hc (c g) (c f)
  dsimp only [μ] at centg centf V
  simp only [centg,centf,V] at ho hs ha
  have hd : bil μ.weight (c g) Δ (c f)=symBil μ.weight (c g) Δ (c f)+skewBil μ.weight (c g) Δ (c f) := by
    unfold symBil skewBil
    ring
  have plus : N=fun x y => O x y+Δ x y := by funext x y; dsimp [Δ,O,N,difference]; ring
  have h := norm_add_le (bil μ.weight (c g) O (c f)) (bil μ.weight (c g) Δ (c f))
  have dh := (norm_add_le _ _).trans (add_le_add hs ha)
  change ‖symBil μ.weight (c g) Δ (c f)+skewBil μ.weight (c g) Δ (c f)‖≤_ at dh
  rw [←hd] at dh
  have newb := h.trans (add_le_add ho dh)
  rw [←bil_add,←plus] at newb
  have b (J : (I → ZMod p) → (I → ZMod p) → ℝ) : ‖bil μ.weight (c g) J (c f)‖=|kernelForm μ μ J g f| := by
    simp only [c,bil_ofReal,Complex.norm_real,Real.norm_eq_abs]
  dsimp only [μ] at b
  rw [b] at ho newb
  exact ⟨ho,newb.trans_eq (by ring)⟩
end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
