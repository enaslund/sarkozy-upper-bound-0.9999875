module

public import Supplement.SelectedMiddleL20TiltCentered
public import Supplement.SelectedMiddleL20TiltPhysicalLinear
public import Supplement.SelectedMiddleL20TiltPositiveScalars

/-! The normalized tilted chamber's constant-to-centered and
centered-to-centered estimates from the three physical numerator terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.PartV
open Completions.Midpoint (amplitude)
variable {p : ℕ} [Fact p.Prime]

noncomputable def num (t : ℝ) (x y : Full p) := K0 x y*(1+2*t*etaBar score x y+t^2*sqMean score x y)

theorem num_symm (t : ℝ) (x y : Full p) : num t y x=num t x y := by
  have e (v : ℝ→ℝ) : (∑ j,v (score j y x))=∑ j,v (score j x y) := by
    simp only [Fin.sum_univ_three,score_swap _ x y]
    change v (score 2 x y)+v (score 1 x y)+v (score 0 x y)=v (score 0 x y)+v (score 1 x y)+v (score 2 x y)
    ring
  have e1 : (∑ j,score j y x)=∑ j,score j x y := e id
  simp only [num,etaBar,sqMean,e1,e (fun a => a^2),K0_symm y x]

theorem num_form (μ : FiniteLaw (Full p)) (t : ℝ) (f g : Full p→ℝ) :
    kernelForm μ μ (num t) f g=
      (1+t^2)*kernelForm μ μ K0 f g+2*t*kernelForm μ μ (fun x y => K0 x y*etaBar score x y) f g+
        t^2*kernelForm μ μ (fun x y => K0 x y*sqMean score x y-K0 x y) f g := by
  rw [←kernelForm_lin3]
  apply congrArg (fun K => kernelForm μ μ K f g)
  funext x y; unfold num; ring

theorem num_abs (μ : FiniteLaw (Full p)) {t a b c : ℝ} (ht : 0≤t) (f g : Full p→ℝ)
    (A : |kernelForm μ μ K0 f g| ≤ a) (B : |kernelForm μ μ (fun x y => K0 x y*etaBar score x y) f g| ≤ b)
    (C : |kernelForm μ μ (fun x y => K0 x y*sqMean score x y-K0 x y) f g| ≤ c) :
    |kernelForm μ μ (num t) f g| ≤ (1+t^2)*a+2*t*b+t^2*c := by
  rw [num_form]
  apply (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add _ _)) _)
  · rw [abs_mul,abs_of_nonneg (show 0≤1+t^2 by positivity)]; gcongr
  · rw [abs_mul,abs_of_nonneg (show 0≤2*t by positivity)]; gcongr
  · rw [abs_mul,abs_of_nonneg (sq_nonneg t)]; gcongr

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem old_one (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (h6 : 6≤Fintype.card (ZMod p)) {R : ℝ} (hR : (Real.sqrt p)⁻¹≤R) (hR0 : R≤1/4096)
    (Zpos : 0<Z0 (F:=ZMod p) h6) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    |kernelForm (halfLaw h6) (halfLaw h6) K0 f (fun _ => 1)| ≤
      (Z0 h6*((Real.sqrt p)⁻¹*(amplitude R/(1-23*R))))*nrm (halfLaw h6) f := by
  let μ := halfLaw (F:=ZMod p) h6
  let r := (Real.sqrt (p:ℝ))⁻¹
  let u := fun x => recOp μ (cutT h6) (fun _ => 1) x-1
  let Z := Z0 (F:=ZMod p) h6
  have D0 : 0<1-23*R := by linarith only [hR0]
  have hr : 0≤r := by unfold r; positivity
  have R0 := hr.trans hR
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have A : nrm μ u^2 ≤ Completions.Midpoint.price p :=
    Completions.Midpoint.row h3 (by omega) h6 (weilBound_of_target w p (by omega)) ao
  have B := Completions.Midpoint.scaled (p:=p) (by omega) hR0 (by simpa only [Completions.r,one_div] using hR)
  have M0 : 0 ≤ amplitude R/(1-23*R) := by unfold amplitude; positivity
  have M : nrm μ u ≤ r*(amplitude R/(1-23*R)) := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg hr M0)).2
    apply le_of_mul_le_mul_left (a:= (p:ℝ)) _ p0
    apply ((mul_le_mul_of_nonneg_left A p0.le).trans B).trans_eq
    unfold Completions.Midpoint.majorant r
    rw [mul_pow,inv_pow,Real.sq_sqrt p0.le,div_pow]; field_simp
  have ek : K0 (F:=ZMod p)=fun x y => Z*cutT h6 x y := by
    funext x y; unfold cutT; change _=Z*(_/Z); field_simp [show Z≠0 from Zpos.ne']
  have form : kernelForm μ μ (cutT h6) f (fun _ => 1)=ip μ f u := by
    rw [kernelForm_apply]
    unfold ip u
    have hzero : μ.expect f=0 := hf
    simp only [mul_sub,mul_one,FiniteLaw.expect_sub,hzero,sub_zero,recOp]
  rw [ek,kernelForm_smul,abs_mul,abs_of_pos Zpos,form]
  exact (mul_le_mul_of_nonneg_left ((abs_ip_le _ _ _).trans (mul_le_mul_of_nonneg_left M (nrm_nonneg _ _)))
    Zpos.le).trans_eq (by ring)

theorem num_mass (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty) (h6 : 6≤Fintype.card (ZMod p))
    (u : ℚ) : kernelForm (halfLaw h6) (halfLaw h6) (num (u:ℝ)) (fun _ => 1) (fun _ => 1)=
      Z0 h6*(graphLaw cut.G hn).expect (individualWeight p u) := by
  rw [←kmass_eq_kernelForm,←weighted_mass h3 hn h6]
  congr 1
  funext x y; rw [individual_weight]; rfl

theorem mixed (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6≤Fintype.card (ZMod p)) {R Q t m : ℝ} (hrR : (Real.sqrt p)⁻¹≤R) (hR0 : R≤1/4096) (ht : 0≤t)
    (Zpos : 0<1-70*Q) (hZ : 1-70*Q ≤ Z0 (F:=ZMod p) h6) (mpos : 0<SelectedPrice.weightMass Q t)
    (hm : SelectedPrice.weightMass Q t ≤ m) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => num t x y/(Z0 h6*m)) f (fun _ => 1)| ≤
      ((Real.sqrt p)⁻¹*rowCoefficient Q R t)*nrm (halfLaw h6) f := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let μ := halfLaw (F:=ZMod p) h6
  let Z := Z0 (F:=ZMod p) h6
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have Z0h := Zpos.trans_le hZ
  have zm := mul_pos Z0h (mpos.trans_le hm)
  have C := square_error hp h3 w ao four h6 f (fun _ => 1)
  rw [d.square,nrm_one,mul_one] at C
  have H := num_abs μ ht f (fun _ => 1) (old_one hp h3 w ao h6 hrR hR0 Z0h f hf)
    (physical_one hp h3 w ao h6 f) C
  have gate := row_scalar d.radius.pos.le hrR ht (by linarith only [hR0]) Zpos hZ mpos hm
  rw [Layer.kernelForm_div_const,abs_div,abs_of_pos zm]
  apply (div_le_div_of_nonneg_right H zm.le).trans
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right gate (nrm_nonneg μ f))
  exact (by ring : _ = _).le

theorem centered (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6≤Fintype.card (ZMod p)) {R Q t m : ℝ} (hrR : (Real.sqrt p)⁻¹≤R) (ht : 0≤t)
    (Zpos : 0<1-70*Q) (hZ : 1-70*Q ≤ Z0 (F:=ZMod p) h6) (mpos : 0<SelectedPrice.weightMass Q t)
    (hm : SelectedPrice.weightMass Q t ≤ m) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    kernelForm (halfLaw h6) (halfLaw h6) (fun x y => num t x y/(Z0 h6*m)) f f ≤
      ((Real.sqrt p)⁻¹*centeredCoefficient Q R t)*nrm (halfLaw h6) f^2 := by
  let μ := halfLaw (F:=ZMod p) h6
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have zm := mul_pos (Zpos.trans_le hZ) (mpos.trans_le hm)
  have C := square_error hp h3 w ao four h6 f f
  rw [d.square,mul_assoc,←sq] at C
  have H := num_abs μ ht f f (old_centered hp h3 w ao four h6 f hf)
    (physical_full hp h3 w h6 f) C
  have gate := centered_scalar d.radius.pos.le hrR ht Zpos hZ mpos hm
  rw [Layer.kernelForm_div_const]
  apply (div_le_div_of_nonneg_right ((le_abs_self _).trans H) zm.le).trans
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right gate (sq_nonneg (nrm μ f)))
  exact (by ring : _ = _).le

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
