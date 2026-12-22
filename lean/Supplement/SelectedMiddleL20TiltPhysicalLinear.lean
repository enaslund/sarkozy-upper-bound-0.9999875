module

public import Supplement.SelectedMiddleL20TiltConditioning
public import Supplement.SelectedMiddleL20TiltSignedErrors
public import Supplement.SelectedMiddleL20TiltLinearRow

/-! Both physical linear-score estimates after internal and external
collisions are removed, including the tested row with the sharper price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open PairTransform Protected.Features.Schur.Uniform
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem independent_full (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*etaBar score x y) f g| ≤
      (257*(Real.sqrt p)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  apply (linear_soft (by omega) h3 w f g).trans
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [rectangle_upper (p:=p) hp,(small_of_prime hp).2]

theorem independent_one (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (f : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*etaBar score x y) f (fun _ => 1)| ≤
      ((Real.sqrt p)⁻¹*(1609476/1000000+105*(Real.sqrt p)⁻¹))*nrm (fullLaw p) f := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let K (j : Fin 3) (x y : Full p) := Ksoft x y*score j x y
  let a := r*(14142136/10000000+127*r)
  let b := r*(2+61*r)
  let C : Fin 3→ℝ := ![a,b,a]
  let μ := fullLaw p
  have H (j : Fin 3) : nrm μ (recOp μ (K j) (fun _ => 1)) ≤ C j := by
    fin_cases j
    · exact core_row_norm hp h3 (weilBound_of_target w p (by omega)) false
    · exact private_row_norm hp h3 w ao
    · exact core_row_norm hp h3 (weilBound_of_target w p (by omega)) true
  have T (j : Fin 3) : |kernelForm μ μ (K j) f (fun _ => 1)| ≤ C j*nrm μ f*nrm μ (fun _ => 1) := by
    rw [nrm_one,mul_one,kernelForm_apply]
    exact (abs_ip_le _ _ _).trans ((mul_le_mul_of_nonneg_left (H j) (nrm_nonneg _ _)).trans_eq (by ring))
  have B := average_priced μ K C f (fun _ => 1) T
  rw [nrm_one,mul_one] at B
  have e (x y : Full p) : Ksoft x y*etaBar score x y=(1/3:ℝ)*∑ j,K j x y := by
    unfold etaBar K; rw [←mul_sum]; ring
  simp only [e]
  apply B.trans
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  change (r*(14142136/10000000+127*r)+r*(2+61*r)+r*(14142136/10000000+127*r))/3 ≤ r*(1609476/1000000+105*r)
  nlinarith only [(small_of_prime hp).1.le]

private theorem row_poly {r : ℝ} (h : Small r) :
    r*(1609476/1000000+105*r)+(257*r)*(3*r) ≤ r*(1609476/1000000+877*r)*(1-9*r^2)^2 := by
  tilted_polynomial

private theorem full_poly {r : ℝ} (h : Small r) :
    257*r+193*r^2*(1-9*r^2) ≤ 258*r*(1-9*r^2) := by tilted_polynomial

private theorem decompose (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y*etaBar score x y) f g=
    kernelForm (halfLaw h6) (halfLaw h6) (fun x y => Ksoft x y*etaBar score x y) f g-
    kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*etaBar score x y) f g := by
  simp only [kernelForm,LinearMap.mk₂_apply,←sum_sub_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [K0_eq]; ring

theorem physical_one (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y*etaBar score x y) f (fun _ => 1)| ≤
      ((Real.sqrt p)⁻¹*(1609476/1000000+1070*(Real.sqrt p)⁻¹))*nrm (halfLaw h6) f := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let μ := halfLaw (F:=ZMod p) h6
  let P := prob (fullLaw p) Avoid
  have S : Small r := small_of_prime hp
  have d := primeRange (show 2^24≤p by omega)
  have P0 : 0<1-9*r^2 := by linarith only [d.sq_small]
  have PP : 1-9*r^2 ≤ P := by simpa only [d.square] using avoid_floor hp (p:=p)
  have W := weilBound_of_target w p (by omega)
  have H := Conditioning.row (fullLaw p) Avoid (hP_pos h6) _ (c:=257*r) (e:=r*(1609476/1000000+105*r)) (t:=3*r)
    (by positivity [S.1]) (by positivity [S.1]) (by positivity [S.1])
    (by change 1-P ≤ (3*r)^2; nlinarith only [PP]) (independent_full hp h3 W) (independent_one hp h3 w ao) f
  have B := linear_deleted hp h3 W h6 f (fun _ => 1)
  rw [nrm_one,mul_one,d.square] at B
  rw [decompose]
  apply ((abs_sub _ _).trans (add_le_add H B)).trans
  change _/P^2*nrm μ f+193*r^2*nrm μ f ≤ r*(1609476/1000000+1070*r)*nrm μ f
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  let N := r*(1609476/1000000+105*r)+257*r*(3*r)
  have n0 : 0 ≤ N := by unfold N; positivity [S.1]
  have T : N/P^2 ≤ r*(1609476/1000000+877*r) := by
    apply (div_le_div_of_nonneg_left n0 (sq_pos_of_pos P0) (pow_le_pow_left₀ P0.le PP 2)).trans
    rw [div_le_iff₀ (sq_pos_of_pos P0)]
    exact row_poly S
  change N/P^2+193*r^2 ≤ r*(1609476/1000000+1070*r)
  linarith only [T]

theorem physical_full (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil)
    (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y*etaBar score x y) f f| ≤
      (258*(Real.sqrt p)⁻¹)*nrm (halfLaw h6) f^2 := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let P := prob (fullLaw p) Avoid
  have S : Small r := small_of_prime hp
  have d := primeRange (show 2^24≤p by omega)
  have P0 : 0<1-9*r^2 := by linarith only [d.sq_small]
  have PP : 1-9*r^2 ≤ P := by simpa only [d.square] using avoid_floor hp (p:=p)
  have W := weilBound_of_target w p (by omega)
  have H := condLaw_abs (fullLaw p) Avoid (hP_pos h6) _ (c:=257*r)
    (fun v => by simpa only [pow_two,mul_assoc] using independent_full hp h3 W v v) f
  have B := linear_deleted hp h3 W h6 f f
  rw [mul_assoc,←sq,d.square] at B
  rw [decompose]
  apply ((abs_sub _ _).trans (add_le_add H B)).trans
  change 257*r/P*nrm (halfLaw h6) f^2+193*r^2*nrm (halfLaw h6) f^2 ≤ 258*r*nrm (halfLaw h6) f^2
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (add_le_add_left (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) S.1.le) P0 PP) _).trans
  change 257*r/(1-9*r^2)+193*r^2 ≤ 258*r
  rw [←le_sub_iff_add_le,div_le_iff₀ P0]
  nlinarith only [full_poly S]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
