module

public import Supplement.PhysicalUpperSoftNineCenteredTransport

/-! Real signed leading forms. Swapping the two halves of the original
channel preserves each edge weight and exchanges its row and column stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem old_edge_swap (h3 : p%4=3) (x y : I → ZMod p) (i j : I) :
    realCoeff (old k) i j*chiRe (x j-y i)=realCoeff (old k) j i*chiRe (y i-x j) := by
  have e : realCoeff (old k) j i = - realCoeff (old k) i j := by exact_mod_cast old_antisymmetric k i j
  have neg : chiRe (x j-y i) = -chiRe (y i-x j) :=
    (congrArg (fun t : ZMod p => chiRe t) (by abel : x j-y i= -(y i-x j))).trans (chiRe_neg (p:=p) (by omega) h3 _)
  rw [neg,e]
  ring

theorem old_star_swap (h3 : p%4=3) (x y : I → ZMod p) :
    softStarPart (realCoeff (old k)) y x=softStarPart (realCoeff (old k)) x y := by
  unfold softStarPart starPart
  simp only [←prod_mul_distrib,old_edge_swap (k:=k) h3 x y]
  rw [sum_comm (f:=fun i j => realCoeff (old k) j i*chiRe (y i-x j))]
  rw [sum_comm (f:=fun i S => ∏ j ∈ S,realCoeff (old k) j i*chiRe (y i-x j))]
  rw [sum_comm (f:=fun S j => ∏ i ∈ S,realCoeff (old k) j i*chiRe (y i-x j))]
  ring

theorem old_kernel_swap (h3 : p%4=3) (x y : I → ZMod p) :
    channelH (old k) y x=channelH (old k) x y := by
  rw [Insertion.cross_kernel,Insertion.cross_kernel]
  have dis : (∀ i j,y i≠x j) ↔ (∀ i j,x i≠y j) := ⟨fun h i j => (h j i).symm,fun h i j => (h j i).symm⟩
  have e (i j : I) : Insertion.cross (old k) y x i j=Insertion.cross (old k) x y j i :=
    congrArg (1+·) (old_edge_swap h3 x y i j)
  simp only [dis,e]
  rw [prod_comm]

theorem physical_real_signed_leads (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (g f : (I → ZMod p) → ℝ)
    (hg : (halfLaw hn).expect g=0) (hf : (halfLaw hn).expect f=0) :
    let μ := halfLaw hn
    let L := kernelForm μ μ (difference (p:=p) (old k) (new φ))
    let γ := 1+(Frame.frameSlope k:ℝ)*rp p
    |(L g f+L f g)/2| ≤ rp p*(cap k false:ℝ)*γ*nrm μ g*nrm μ f ∧
    |(L g f-L f g)/2| ≤ rp p*(cap k true:ℝ)*γ*nrm μ g*nrm μ f := by
  dsimp only
  let μ := halfLaw hn
  let c := fun t : (I → ZMod p) → ℝ => fun x => (t x:ℂ)
  have cent0 (t : (I → ZMod p) → ℝ) (ht : μ.expect t=0) : cent μ.weight (c t)=c t := by
    funext x
    simp only [cent,c,muE_ofReal,ht,Complex.ofReal_zero,sub_zero]
  have V (t : (I → ZMod p) → ℝ) : Real.sqrt (∑ x,μ.weight x*‖c t x‖^2)=nrm μ t := by
    rw [show (∑ x,μ.weight x*‖c t x‖^2)=μ.expect (fun x => t x^2) from real_energy μ t]
    simp [nrm,Recentering.ip,pow_two]
  obtain ⟨hs,ha⟩ := physical_star_prices hp h3 w hn φ hc (c g) (c f)
  dsimp only [μ] at cent0 V
  simp only [cent0 g hg,cent0 f hf,V] at hs ha
  simp only [symBil,skewBil,c,bil_ofReal,Complex.conj_ofReal,
    ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs] at hs ha
  exact ⟨hs,ha⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
