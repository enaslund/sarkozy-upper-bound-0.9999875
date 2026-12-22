module

public import Supplement.SelectedUpperRowLayerJointMean
public import Supplement.SelectedUpperRowLayerJointPhysical

/-! Only the signed 12-coordinate singleton block and its higher-arm
features survive at order 1/sqrt(p) on the independent product. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.Labellings
open LayerCycles (X Y chart)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev densityCap : ℝ := 4000000000001/1000000000000

theorem pinned_density (hp : 10^14≤p) (lo : 120000000000000≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective (unc b)) (i : I) (u : ZMod p) :
    (coord hp h3 W b hb i).weight u≤densityCap/(p:ℝ) := by
  have high : (120000000000000:ℝ)≤p := by exact_mod_cast lo
  have a := (LayerCycles.allowed_card h3 W b hb i.1 i.2).1
  change (if u∈LayerCycles.allowed b i.1 i.2 then ((LayerCycles.allowed b i.1 i.2).card:ℝ)⁻¹ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ (by linarith : (0:ℝ)<(LayerCycles.allowed b i.1 i.2).card) (by linarith : (0:ℝ)<p)]
    dsimp only [densityCap]
    linarith
  · positivity

theorem disjoint_support (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (t : ZMod p) :
    ∃ a : Fin 2→Fin 3,∀ l j, j≠a l → (coord hp h3 W b hb (l,j)).weight t=0 := by
  classical
  have choose (l : Fin 2) : ∃ k : Fin 3,∀ j,j≠k → (coord hp h3 W b hb (l,j)).weight t=0 := by
    by_cases non : ∃k,(coord hp h3 W b hb (l,k)).weight t≠0
    · obtain ⟨k,hk⟩ := non
      exact ⟨k,fun j ne=>LayerCycles.no_overlap hp h3 W b hb l k j ne.symm t hk⟩
    · exact ⟨0,fun j _=>by by_contra z;exact non ⟨j,z⟩⟩
  choose a ha using choose
  exact ⟨a,ha⟩

theorem matching_kernel (h3 : p%4=3) (x y : I→ZMod p) :
    starKernel DE J x y = refStar matchSign x y := by
  unfold refStar
  rw [starKer_eq_starKernel h3 matchSign (by decide +kernel)]
  change starKernel DE (sets2 I) x y = starKernel (fun i j=>(matchSign i j:ℝ)) (sets2 (Fin 6)) (x ∘ order.symm) (y ∘ order.symm)
  exact starKernel_equiv order.symm DE x y

def FeatureLower (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (a : ℝ) : Prop :=
  let ν := coord hp h3 W b hb
  ∀ v : EuclideanSpace ℝ ((I→ZMod p) ⊕ (I→ZMod p)),
    -a*‖v‖^2 ≤ densityCap*Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J v)

theorem product_of_features (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) {a : ℝ} (H : FeatureLower hp h3 W b hb a) :
    ProductLower hp h3 W b hb (a+11523*(√(p:ℝ))⁻¹) := by
  let ν := coord hp h3 W b hb
  let lam := blockLaw ν
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have dE (i j : I) : DE i j= -DE j i := by
    dsimp only [DE]
    exact_mod_cast (show ∀i j,mcoeff i j= -mcoeff j i by decide +kernel) i j
  have ed (i j : I) : |DE i j|≤1 := by
    dsimp only [DE]
    rw [←Int.cast_abs]
    exact_mod_cast (show ∀i j,|mcoeff i j|≤1 by decide +kernel) i j
  have fd (i j : I) : |D i j|≤1 := by dsimp only [D,coeff];split <;> norm_num
  intro v
  let f := cen lam (Restrict.dewL lam v)
  let g := cen lam (Restrict.dewR lam v)
  have hf : lam.expect f=0 := FiveType.expect_cen .. 
  have hg : lam.expect g=0 := FiveType.expect_cen ..
  have normsum : nrm lam f^2+nrm lam g^2≤‖v‖^2 := by
    have de := ip_dew_le lam v
    rw [ip_self_eq,ip_self_eq] at de
    have nf := pow_le_pow_left₀ (FiveType.nrm_nonneg lam f) (RowsA.nrm_cen_le lam (Restrict.dewL lam v)) 2
    have ng := pow_le_pow_left₀ (FiveType.nrm_nonneg lam g) (RowsA.nrm_cen_le lam (Restrict.dewR lam v)) 2
    exact (add_le_add nf ng).trans de
  have e (u : (I→ZMod p)→ℝ) (hu : lam.expect u=0) :
      |kf lam (meanKernel ν DE J) u u|≤48*(4001/1000*10*r^2)*nrm lam u*nrm lam u := by
    have h := mean_cost hp h3 W b hb mcoeff ed u u hu hu
    rw [costs.1] at h
    exact h
  have fmean : |kf lam (meanKernel ν D J) f g|≤240*(4001/1000*10*r^2)*nrm lam f*nrm lam g := by
    have h := mean_cost hp h3 W b hb coeff fd f g hf hg
    rw [costs.2] at h
    exact h
  have qmean : -(11523*r^2)*‖v‖^2≤qmeanStar ν DE D J v := by
    change _≤kf lam (meanKernel ν DE J) f f+2*kf lam (meanKernel ν D J) f g+kf lam (meanKernel ν DE J) g g
    have main := mul_le_mul_of_nonneg_left normsum (show 0≤11523*r^2 by positivity)
    have ds := mul_nonneg (sq_nonneg r) (sq_nonneg (nrm lam f-nrm lam g))
    have ea := mul_nonneg (sq_nonneg r) (add_nonneg (sq_nonneg (nrm lam f)) (sq_nonneg (nrm lam g)))
    nlinarith only [(abs_le.mp (e f hf)).1,(abs_le.mp (e g hg)).1,(abs_le.mp fmean).1,ds,ea,main]
  have ek : refStar (p:=p) matchSign=starKernel DE J := funext fun x=>funext fun y=>(matching_kernel h3 x y).symm
  have fk : refStar (p:=p) sign=starKernel D J := funext fun x=>funext fun y=>(kernel_eq h3 x y).symm
  change -((a+11523*r)*r)*‖v‖^2≤Restrict.qTc lam (refStar matchSign) (refStar sign) v
  rw [ek,fk,qTc_star_decomp h3 ν dE J (κ:=densityCap) (by norm_num [densityCap])]
  have spec := mul_le_mul_of_nonneg_right (H v) hr
  change -a*‖v‖^2*r≤densityCap*Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (starFeat ν densityCap J v)*r at spec
  change _ ≤ densityCap*r*_ + _
  linarith only [spec,qmean]

theorem physical_of_features (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) {a : ℝ} (ha : 0≤a)
    (H : FeatureLower hp h3 W (chart p b) (LayerCycles.middle_inj n b he) a) :
    JointBlockLower (nubOf (LayerCycles.E n) b) (matchCov (kernelOf (LayerCycles.E n) (LayerCycles.E n) b))
      (foldCov (nubOf (LayerCycles.E n) b) (foldUnit (LayerCycles.E n) (F n) b))
      (physicalPrice p (a+11523*(√(p:ℝ))⁻¹)) :=
  physical_of_product hp h3 W n b he (by positivity) (product_of_features hp h3 W _ _ H)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
