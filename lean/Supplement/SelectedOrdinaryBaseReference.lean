module

public import Supplement.SelectedUpperRowOrdinaryLayerPure
public import Supplement.SelectedOrdinaryBaseArms
public import Supplement.SelectedOrdinaryBaseStarMean
public import Supplement.SelectedOrdinaryBaseCollision
public import Supplement.SelectedOrdinaryCompressedBound

/-! Transfer the star bound through the injectivity restriction and add
the extracted nonstars and the full cross-injection correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev productPrice (d : Bool) : ℝ := if d then 17570/100 else 8455/100
noncomputable abbrev strictPrice (d : Bool) : ℝ := if d then 17571/100 else 8456/100
noncomputable abbrev rawPrice (d : Bool) : ℝ := if d then 181 else 85
def codePrice (d : Bool) : ℕ := if d then 16415361 else 1264480

theorem product_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) (frame : ScalarFrame p d) :
    PerpBound (blockLaw (sites hp W hb)) (Coll.starKer (matrix d)) (productPrice d*(√(p:ℝ))⁻¹) := by
  let ν := sites hp W hb
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  intro f g hf hg
  have H := pure_of_arms (by omega) ν d frame (density hp W hb) (arm_energy hp h3 W hb) (feature_disjoint hp h3 W hb) f g hf hg
  have M := mean_kernel hp W hb d f g hf hg
  have total := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  have K (x y : Flat p) : Coll.starKer (matrix d) x y=starKernel (coeff d) J x y := starKer_eq_starKernel h3 (matrix d) (signs d) x y
  change |kf (blockLaw ν) (Coll.starKer (matrix d)) f g|≤_
  rw [show (Coll.starKer (matrix d) : Flat p→Flat p→ℝ)=starKernel (coeff d) J from funext fun x=>funext fun y=>K x y,kf_eq_bform,
    show (starKernel (coeff d) J : Flat p→Flat p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν (coeff d) J x y,bform_add]
  apply (abs_add_le ..).trans
  apply (add_le_add H M).trans
  have bnd : 24*3^(degree d)*κ*r*(46*r)≤(productPrice d-(lead d+2/5))*r := by
    cases d <;> norm_num only [degree,κ,c,productPrice,lead,Bool.false_eq_true,ite_false,ite_true] <;>
      nlinarith only [mul_le_mul_of_nonneg_right (rate hp) hr,hr]
  have mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bnd (FiveType.nrm_nonneg (blockLaw ν) f)) (FiveType.nrm_nonneg (blockLaw ν) g)
  linarith only [mul]

theorem strict_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) (frame : ScalarFrame p d) :
    PerpBound (law hp W hb) (Coll.starKer (matrix d)) (strictPrice d*(√(p:ℝ))⁻¹) := by
  classical
  let ν := sites hp W hb
  let lam := blockLaw ν
  let K := Coll.starKer (F:=ZMod p) (matrix d)
  have prob : 1-1/1000000≤prob lam Function.Injective := by
    have h := strict_mass hp W hb
    rw [show (10:ℝ)^6=1000000 by norm_num] at h
    exact h
  have q : 0<Peyre.prob lam Function.Injective := (by norm_num : (0:ℝ)<1-1/1000000).trans_le prob
  have eq : law hp W hb=Peyre.condLaw lam Function.Injective q := by
    apply FiniteLaw.ext
    intro x
    rw [show (Peyre.condLaw lam Function.Injective q).weight x=_ from Coll.strict_product_weight (A b) (positive hp W hb) q x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]
  have sk : ∀ f g, lam.expect f=0 → lam.expect g=0 → |Cuts.kernelForm lam lam K f g| ≤
      (productPrice d*(√(p:ℝ))⁻¹)*nrm lam f*nrm lam g := by
    intro f g i j
    rw [←Restrict.kf_eq_kernelForm]
    exact product_star hp h3 W hb d frame f g i j
  rw [eq]
  intro f g hf hg
  rw [Restrict.kf_eq_kernelForm]
  have H := Cuts.restriction_centred_I0 lam lam Function.Injective Function.Injective q q
    (by norm_num : (0:ℝ)<1-1/1000000) prob prob K (show 0≤productPrice d*(√(p:ℝ))⁻¹ by cases d <;> unfold productPrice <;> positivity) sk f g hf hg
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/1000000)]
  cases d <;> norm_num only [productPrice,strictPrice,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))]

theorem raw_of_total (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) (frame : ScalarFrame p d)
    (h4 : Sarkozy.Extraction.FourCycleBound p)
    (total : ∑e∈Compressed.physical d,Compressed.groupSum d e≤codePrice d) :
    PerpBound (law hp W hb) (Coll.rawKer (matrix d)) (rawPrice d*(√(p:ℝ))⁻¹) := by
  let μ := law hp W hb
  let r := (√(p:ℝ))⁻¹
  have ns := Compressed.nonstar_of_total d hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ
    (fun _=>rfl) _ total
  have col := collision_matrix d hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ
    (fun _=>rfl)
  intro f g hf hg
  have eq : kf μ (Coll.rawKer (matrix d)) f g = kf μ (Coll.starKer (matrix d)) f g +
      kf μ (Coll.nsKer (matrix d)) f g - kf μ (pinKer (matrix d)) f g := by
    simp only [kf,Coll.rawKer_expansion,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_one]
    have zero : ∑ x,∑ y,μ.weight x*μ.weight y*(f x*g y)=0 := by
      calc
        _ = μ.expect f * μ.expect g := by
          unfold FiniteLaw.expect
          rw [sum_mul]
          apply sum_congr rfl
          intro x _
          rw [mul_sum]
          exact sum_congr rfl fun y _=>by ring
        _ = 0 := by rw [hf,zero_mul]
    rw [zero,zero_add]
  have hstar := strict_star hp h3 W hb d frame f g hf hg
  have budget : strictPrice d*r+(13/5)*(codePrice d:ℝ)*r^2+589824*r^2≤rawPrice d*r := by
    have hr : 0≤r := by positivity
    have bound := mul_le_mul_of_nonneg_right (rate hp) hr
    change r*r≤(1/10^7)*r at bound
    cases d <;> norm_num only [codePrice,rawPrice,strictPrice,Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat] <;> nlinarith only [bound,hr]
  rw [eq]
  have H := ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hstar (ns f g)) (col f g))
  apply H.trans
  have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g)
  dsimp only [μ,r] at *
  linarith only [B]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
