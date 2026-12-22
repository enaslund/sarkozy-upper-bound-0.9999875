module

public import Supplement.SelectedUpperRootHistoricalDegreeTrace
public import Supplement.SelectedUpperRootHistoricalMidpointFrame
import all Supplement.SelectedUpperRootFrameKernel

/-! The Fourier output of the explicit column-star product is controlled by
the proved physical signed synthesis matrix on its 36 singleton inputs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeModel
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.Characters
open scoped BigOperators ComplexConjugate

variable (c : Cut) {p : ℕ} [Fact p.Prime]

noncomputable def density (j : Site c) (x : Site c→ZMod p) (a : ZMod p) : ℝ :=
  ∏ i ∈ (physical c).Nset j, (1+sign c p i j*chiRe (a-x i))
noncomputable def model (j : Site c) (x : Site c→ZMod p) (a : ZMod p) : ℝ := (p:ℝ)⁻¹*density c j x a

theorem cov (j : Site c) (s b : ZMod p) (hs : s≠0) (hSq : IsSquare s) (x : Site c→ZMod p) (a : ZMod p) :
    model c j (affLab s b x) (s*a+b)=model c j x a := by
  have e (i : Site c) : s*a+b-(s*x i+b)=s*(a-x i) := by ring
  simp only [model,density,affLab,e,chiRe_mul,chiRe_of_isSquare hs hSq,one_mul]

private noncomputable def piece : Index c → Site c → (Site c→ZMod p) → ZMod p → ℝ
  | .inl i, j,x,a => (p:ℝ)⁻¹*(sign c p i j*chiRe (a-x i))
  | .inr S, j,x,a => right c p S j*SpectralC.starKer S.val x a

private theorem expand (j : Site c) (x : Site c→ZMod p) (a : ZMod p) :
    model c j x a = (p:ℝ)⁻¹ + ∑ t : Index c,piece c t j x a := by
  let N := (physical c).Nset j
  let prod (S : Finset (Site c)) := ∏ i ∈ S,sign c p i j*chiRe (a-x i)
  have he : ∑ S ∈ N.powerset.filter (fun S=>S.Nonempty),prod S =
      (∑ i,sign c p i j*chiRe (a-x i))+∑ S ∈ pairs c,right c p S j*(∏ i ∈ S,chiRe (a-x i)) := by
    have hc := RootFrame.cols c j x (fun _=>a)
    simp only [RootFrame.column,prod_mul_distrib,prod,N] at *
    exact hc
  have hS : N.powerset.filter (fun S=>S.Nonempty)=N.powerset.erase ∅ := by
    ext S; simp [and_comm,nonempty_iff_ne_empty]
  rw [hS] at he
  have hsplit := sum_erase_add _ prod (empty_mem_powerset N)
  have he' : density c j x a=1+(∑ i,sign c p i j*chiRe (a-x i))+∑ S ∈ pairs c,right c p S j*(∏ i ∈ S,chiRe (a-x i)) := by
    rw [density,prod_one_add]
    change (∑ S ∈ N.powerset,prod S)=_
    rw [←hsplit,he,show prod ∅=1 by simp only [prod,prod_empty]]
    ring
  rw [model,he',Fintype.sum_sum_type]
  simp only [piece,SpectralC.starKer]
  rw [sum_coe_sort (pairs c) (fun S=>right c p S j*((p:ℝ)⁻¹*(∏ i ∈ S,chiRe (a-x i))))]
  simp only [mul_add,mul_one,mul_sum]
  rw [add_assoc]
  congr 2
  exact sum_congr rfl fun S _ => by ring

noncomputable def coeff : Index c → Site c → ℂ
  | .inl i,j => gaussEig (1:ZMod p)*(sign c p i j:ℂ)
  | .inr S,j => (rp p:ℂ)*(right c p S.val j:ℂ)

private lemma kern_const {Y : Type*} (K : Y→ZMod p→ℝ) (z : ℂ) (h : ZMod p→ℂ) (y : Y) :
    kerMap K (fun a=>z*h a) y = z*kerMap K h y := by
  unfold kerMap; rw [mul_sum]; exact sum_congr rfl fun _ _=>by ring

private theorem term (hp2 : p≠2) (t : Index c) (j : Site c) (x : Site c→ZMod p) :
    kerMap (piece c t j) (ech (1 : ZMod p)) x =
    coeff c (p:=p) t j * kerMap (SpectralD.featKer (pairs c) t) (ech (1:ZMod p)) x := by
  cases t with
  | inl i =>
    change _ = (gaussEig (1:ZMod p)*(sign c p i j:ℂ))*kerMap (vertKer i) (ech 1) x
    rw [kerMap_vertKer,show gaussEig (1:ZMod p)*(sign c p i j:ℂ)*ech 1 (x i) =
      (sign c p i j:ℂ)*(gaussEig 1*ech 1 (x i)) by ring,←gaussOp_ech hp2]
    unfold kerMap piece gaussOp
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,show ∀ z : ZMod p, ((chiRe z:ℝ):ℂ)=chiC p z by intro z; unfold chiRe; rw [chiC_apply,Complex.ofReal_intCast],mul_sum]
    exact sum_congr rfl fun _ _=>by ring
  | inr S =>
    have e := kerMap_const_mul (rp p)⁻¹ (SpectralC.starKer S.val) (ech (1:ZMod p)) x
    have e' := kerMap_const_mul (right c p S.val j) (SpectralC.starKer S.val) (ech (1:ZMod p)) x
    change _ = (rp p:ℂ)*(right c p S.val j:ℂ)*kerMap (fun y a=>(rp p)⁻¹*SpectralC.starKer S.val y a) (ech 1) x
    rw [e,show kerMap (piece c (.inr S) j) (ech (1:ZMod p)) x=_ from e',Complex.ofReal_inv]
    field_simp [rp_ne_zero (p:=p)]

noncomputable def vector (w : Site c→ℂ) (t : Index c) : ℂ := ∑ j, coeff c (p:=p) t j*w j

private theorem output (hp2 : p≠2) (w : Site c→ℂ) (x : Site c→ZMod p) :
    DegreeTrace.mode (model c) w x =
      ∑ t,kerMap (SpectralD.featKer (pairs c) t) (fun a=>vector c (p:=p) w t*ech 1 a) x := by
  have hc (j : Site c) : kerMap (model c j) (ech (1:ZMod p)) x = ∑ t,kerMap (piece c t j) (ech 1) x := by
    unfold kerMap
    simp only [expand,Complex.ofReal_add,Complex.ofReal_sum,add_mul,sum_add_distrib,←mul_sum,sum_ech,
      ite_eq_right (one_ne_zero : (1:ZMod p)≠0),mul_zero,zero_add,sum_mul]
    rw [sum_comm]
  simp_rw [kern_const]
  simp only [DegreeTrace.mode,hc,term c hp2,vector,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

private noncomputable def extend (w : Site c→ℂ) : Index c→ℂ | .inl j => w j | .inr _ => 0

private theorem vector_bound (hp2 : p≠2) (hp3 : p%4=3) (w : Site c→ℂ) :
    ∑ t,‖vector c (p:=p) w t‖^2 ≤ ((rp p)*(MidpointFrame.raw c:ℝ))^2*Spectral.sqn w := by
  let A := matI (starM0 (left c p) (right c p) (pairs c)) (starM1 (sign c p) (pairs c))
  have h := normLe_mulV (MidpointFrame.matrix c p hp3) ((Rat.cast_nonneg (K:=ℝ)).mpr (MidpointFrame.raw_nonneg c)) (extend c w)
  change vnorm (mulV A (extend c w))≤_*vnorm (extend c w) at h
  have hs := pow_le_pow_left₀ (vnorm_nonneg _) h 2
  have hv (t : Index c) : ‖vector c (p:=p) w t‖=rp p*‖mulV A (extend c w) t‖ := by
    cases t with
    | inl i =>
      simp only [vector,coeff,mulV,Fintype.sum_sum_type,extend,A,matI,starM0,starM1,mul_zero,sum_const_zero,
        add_zero,Complex.ofReal_zero,zero_add]
      simp only [mul_assoc,←mul_sum,norm_mul,Complex.norm_I,one_mul,norm_gaussEig hp2 (one_ne_zero:(1:ZMod p)≠0)]
    | inr S =>
      simp only [vector,coeff,mulV,Fintype.sum_sum_type,extend,A,matI,starM0,starM1,mul_zero,sum_const_zero,
        add_zero,Complex.ofReal_zero,mul_assoc,←mul_sum,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold rp; positivity : 0≤rp p)]
  have hExt : vnorm (extend c w)^2 = Spectral.sqn w := by
    rw [vnorm_sq,Fintype.sum_sum_type]
    simp [extend,Spectral.sqn]
  rw [mul_pow,hExt,vnorm_sq] at hs
  simp_rw [hv,mul_pow,←mul_sum]
  calc _ ≤ rp p^2*((MidpointFrame.raw c:ℝ)^2*Spectral.sqn w) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
       _ = _ := by ring

theorem bound (hp : 2^46≤p) (hp3 : p%4=3) (hw : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (w : Site c→ℂ) :
    ∑ x,((physical c).halfLaw hne).weight x*‖DegreeTrace.mode (model c) w x‖^2 ≤
      (1+(MidpointFrame.feature c:ℝ)*rp p)*(rp p*(MidpointFrame.raw c:ℝ))^2*Spectral.sqn w := by
  have hp2 : p≠2 := by omega
  have h := MidpointFrame.synthesis c hp hp3 hw hne (fun t a=>vector c (p:=p) w t*ech 1 a) (fun t=>by
    rw [meanC_smul,meanC_ech,ite_eq_right (one_ne_zero:(1:ZMod p)≠0),mul_zero])
  simp only [l2sq_const_mul,l2sq_ech,mul_one,←output c hp2] at h
  have hr : 0≤rp p := by unfold rp; positivity
  apply h.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (vector_bound c hp2 hp3 w) (by positivity)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeModel
