module

public import Supplement.PhysicalUpperSoftNineSignedLeading
public import Supplement.PhysicalUpperSoftNineCorrectionEffect

/-! The two signed comparison prices on the common one-half graph law.
The unsoftened kernel and its full star are symmetric. Only the softened
remainder is charged to the skew difference. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable abbrev oldCenteredPrice (p : ℕ) (k : Fin 3) :=
  centeredPrice p k 4 (oldRestPrice k) (oldTraceTable k)
noncomputable def oldErrorPrice (p : ℕ) (k : Fin 3) :=
  (oldRestPrice k/p:ℝ)+massError p (oldTraceTable k) (oldRestPrice k)*oldCenteredPrice p k
noncomputable def newErrorPrice (p : ℕ) (k : Fin 3) (C : ℝ) :=
  (newRestPrice k/p:ℝ)+massError p (newTraceTable k) (newRestPrice k)*rawCenteredPrice p k+
    2*C*(rawCenteredPrice p k+marginalPrice p (newTraceTable k) (newRestPrice k))

private theorem normalization_error (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (D : Coeff) (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) {e c v : ℝ}
    (hm : |kmass (halfLaw hn) (channelH D)-1|≤e) (hz : 0<kmass (halfLaw hn) (channelH D))
    (hnorm : |kernelForm (halfLaw hn) (halfLaw hn) (rawNorm hn D) f g|≤c*nrm (halfLaw hn) f*nrm (halfLaw hn) g)
    (hrest : |kernelForm (halfLaw hn) (halfLaw hn) (rest D) f g|≤v*nrm (halfLaw hn) f*nrm (halfLaw hn) g) :
    let μ := halfLaw hn
    |kernelForm μ μ (rawNorm hn D) f g-kernelForm μ μ (softStarPart (realCoeff D)) f g|≤(v+e*c)*nrm μ f*nrm μ g := by
  intro μ
  let z := kmass μ (channelH D)
  let L := kernelForm μ μ (softStarPart (realCoeff D)) f g
  let T := kernelForm μ μ (rest D) f g
  let Q := kernelForm μ μ (rawNorm hn D) f g
  have he : channelH (p:=p) D=fun x y => 1+softStarPart (realCoeff D) x y+rest D x y := by
    funext x y
    exact (raw_expansion D x y).trans (by unfold rest; ring)
  have eq : Q*z=L+T := by
    change kernelForm μ μ (fun x y => channelH D x y/z) f g*z=_
    rw [PositiveRoots.Layer.kernelForm_div_const,div_mul_cancel₀ _ hz.ne',he,
      PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.Layer.kernelForm_const_one,hf,zero_mul,zero_add]
  have ee : |1-z|≤e := (abs_sub_comm 1 z).le.trans hm
  have b := mul_le_mul ee hnorm (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [←abs_mul] at b
  change |Q-L|≤_
  rw [show Q-L=(1-z)*Q+T by linarith only [eq]]
  exact (abs_add_le ..).trans ((add_le_add b hrest).trans_eq (by ring))

private theorem half_error {a b a' b' v : ℝ} (x : |a-b|≤v) (y : |a'-b'|≤v) :
    |(a+a')/2-(b+b')/2|≤v ∧ |(a-a')/2-(b-b')/2|≤v := by
  obtain ⟨_,_⟩ := abs_le.mp x
  obtain ⟨_,_⟩ := abs_le.mp y
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem physical_signed_repair (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) {C : ℝ}
    (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C) (f g : (I → ZMod p) → ℝ)
    (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let Δ := fun u v => chartForm P.pair u v-kernelForm μ μ (rawNorm hn (old k)) u v
    let γ := 1+(Frame.frameSlope k:ℝ)*rp p
    |(Δ f g+Δ g f)/2| ≤ (rp p*(cap k false:ℝ)*γ+oldErrorPrice p k+newErrorPrice p k C)*nrm μ f*nrm μ g ∧
    |(Δ f g-Δ g f)/2| ≤ (rp p*(cap k true:ℝ)*γ+newErrorPrice p k C)*nrm μ f*nrm μ g := by
  intro μ Δ γ
  let ww := weilBound_of_target w p (by omega : p≠2)
  let O := kernelForm μ μ (rawNorm hn (old k))
  let Q := chartForm P.pair
  let L := kernelForm μ μ (softStarPart (p:=p) (realCoeff (old k)))
  let J := kernelForm μ μ (softStarPart (p:=p) (realCoeff (new φ)))
  let ao := oldErrorPrice p k
  let an := newErrorPrice p k C
  have m := physical_raw_moments hp h3 ww h4 hn φ changed
  have norm := physical_normalized_bounds hp h3 ww h4 hn φ changed
  have oz : 0<kmass μ (channelH (old k)) := (by norm_num : (0:ℝ)<499999/500000).trans_le norm.1.2.1
  have nz : 0<kmass μ (channelH (new φ)) := (by norm_num : (0:ℝ)<499999/500000).trans_le norm.2.2.1
  have each (u v) (hu : μ.expect u=0) (hv : μ.expect v=0) :
      |O u v-L u v|≤ao*nrm μ u*nrm μ v ∧ |Q u v-J u v|≤an*nrm μ u*nrm μ v := by
    have ⟨co,cn⟩ := physical_centered_prices hp h3 ww h4 hn φ changed u v hu hv
    have ⟨ro,rn⟩ := physical_rest_prices hp h3 ww h4 hn φ changed u v
    have o := normalization_error hn _ u v hu m.1.1 oz co ro
    have n := normalization_error hn _ u v hu m.2.1 nz cn rn
    have h := physical_correction_effect hp h3 w h4 hn hn₂ φ changed P u v hu hv
    dsimp only at h n
    refine ⟨o,?_⟩
    exact (abs_sub_le (Q u v) (kernelForm μ μ (rawNorm hn (new φ)) u v) (J u v)).trans
      ((add_le_add h n).trans_eq (by dsimp only [an,newErrorPrice];ring))
  have eo : O g f=O f g := by
    have t : (fun x y => rawNorm hn (old k) y x)=rawNorm hn (old k) := by
      funext x y; change channelH (old k) y x/_=channelH (old k) x y/_; rw [old_kernel_swap h3]
    exact (kernelForm_transpose μ μ _ g f).symm.trans (congrArg (fun H => kernelForm μ μ H f g) t)
  have el : L g f=L f g := by
    have t : (fun x y => softStarPart (realCoeff (old k)) y x)=softStarPart (p:=p) (realCoeff (old k)) :=
      funext fun x => funext fun y => old_star_swap h3 x y
    exact (kernelForm_transpose μ μ _ g f).symm.trans (congrArg (fun H => kernelForm μ μ H f g) t)
  have diff (u v) : kernelForm μ μ (difference (old k) (new φ)) u v=J u v-L u v := by
    simp only [difference,kernelForm,LinearMap.mk₂_apply,J,L,←sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have ⟨os,ns⟩ := each f g hf hg
  have nn := (each g f hg hf).2
  rw [mul_right_comm an] at nn
  have ⟨ds,da⟩ := half_error ns nn
  have sig := physical_real_signed_leads hp h3 ww hn φ changed f g hf hg
  dsimp only at sig
  let T := kernelForm μ μ (difference (p:=p) (old k) (new φ))
  change |(T f g+T g f)/2| ≤ rp p*(cap k false:ℝ)*γ*nrm μ f*nrm μ g ∧
    |(T f g-T g f)/2| ≤ rp p*(cap k true:ℝ)*γ*nrm μ f*nrm μ g at sig
  have dfg : T f g=J f g-L f g := diff f g
  have dgf : T g f=J g f-L g f := diff g f
  rw [dfg,dgf,el] at sig
  change |((Q f g-O f g)+(Q g f-O g f))/2|≤_ ∧ |((Q f g-O f g)-(Q g f-O g f))/2|≤_
  rw [eo]
  change _ ≤ (rp p*(cap k false:ℝ)*γ+ao+an)*nrm μ f*nrm μ g ∧ _ ≤ (rp p*(cap k true:ℝ)*γ+an)*nrm μ f*nrm μ g
  have t₁ := abs_le.mp sig.1
  have t₂ := abs_le.mp sig.2
  have s₁ := abs_le.mp ds
  have s₂ := abs_le.mp da
  have s₀ := abs_le.mp os
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith only [t₁.1,t₁.2,t₂.1,t₂.2,s₁.1,s₁.2,s₂.1,s₂.2,s₀.1,s₀.2]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
