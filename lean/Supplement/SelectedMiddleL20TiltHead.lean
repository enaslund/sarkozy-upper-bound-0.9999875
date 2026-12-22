module

public import Supplement.SelectedMiddleL20TiltSquareGlobal

/-! The unweighted rectangle has no head-to-remainder coupling. For the
linear score the actual normalized mass vector costs at most 2/√p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def linearScore (x y : Full p) := Ksoft x y*etaBar score x y

theorem lift_norm_core (f : CoreT (ZMod p)→ℝ) : nrm (fullLaw p) (coreLift f)=nrm coreLaw f := by
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  simp only [nrm_sq_expect,fullLaw,FiniteLaw.expect_product,coreLift,FiniteLaw.expect_const]

theorem unit_close (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    nrm (fullLaw p) (fun x=>coreLift unitCore x-1) ≤ 10*(Real.sqrt (p:ℝ))⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let μ := coreLaw (F:=ZMod p)
  let a := aNorm p
  let E : CoreT (ZMod p)→ℝ := fun C=>rmass C-1
  have h := small_of_prime (p:=p) hp
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have hE : nrm μ E ≤ 5*r := (mass_variation h3 (by omega) w ao).trans d.dA
  have ha : a ≠ 0 := point_mass (by omega) h3 w
  have am : |a-1|≤5*r := by
    have l := (Cuts.abs_expect_le_nrm μ E).trans hE
    have e := abs_ip_le μ rmass (fun _=>1)
    simp only [ip,mul_one,nrm_one] at e
    change |μ.expect rmass|≤a at e
    change |μ.expect (fun C=>rmass C-1)|≤5*r at l
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at l
    have u : a≤1+380*r^2 := d.a h3 w ao
    have hh : 380*r≤5 := by linarith only [h.2]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp l).1,(le_abs_self _).trans e],
      by nlinarith only [u,mul_le_mul_of_nonneg_right hh h.1.le]⟩
  have zu : nrm μ unitCore=1 := by
    apply (sq_eq_sq₀ (nrm_nonneg _ _) (by norm_num : (0:ℝ)≤1)).mp
    rw [nrm_sq_expect,unit_square ha,one_pow]
  have t := nrm_add_le μ E (fun C=>(1-a)*unitCore C)
  rw [nrm_smul,zu,mul_one,abs_sub_comm] at t
  have eq : (fun C=>E C+(1-a)*unitCore C)=fun C=>unitCore C-1 := by
    funext C;dsimp only [E,unitCore];change rmass C-1+(1-a)*(rmass C/a)=rmass C/a-1
    field_simp;ring
  rw [eq] at t
  change nrm (fullLaw p) (coreLift (fun C=>unitCore C-1))≤10*r
  rw [lift_norm_core];linarith only [t,hE,am]

theorem soft_unit (h3 : p%4=3) (ha : aNorm p≠0) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft F (coreLift unitCore)=
      aNorm p^2*ip (fullLaw p) F (coreLift unitCore) := by
  let ν := fullLaw p
  let a := aNorm p
  have row (x : Full p) : ν.expect (fun y=>Ksoft x y*coreLift unitCore y)=a^2*coreLift unitCore x := by
    rw [show ν=(coreLaw (F:=ZMod p)).product pairLaw from rfl,FiniteLaw.expect_product]
    have e (C : CoreT (ZMod p)) (b : PairT (ZMod p)) : Ksoft x (C,b)*coreLift unitCore (C,b)=
        Rk x.1 b*(Rk C x.2*unitCore C) := by unfold Ksoft coreLift;ring
    simp only [e,FiniteLaw.expect_mul_const]
    change coreLaw.expect (fun C=>rmass x.1*(Rk C x.2*unitCore C))=_
    rw [FiniteLaw.expect_const_mul,show coreLaw.expect (fun C=>Rk C x.2*unitCore C)=a from adj_unit h3 ha _]
    change rmass x.1*a=a^2*(rmass x.1/a);field_simp
  rw [kernelForm_apply]
  change ν.expect (fun x=>F x*ν.expect (fun y=>Ksoft x y*coreLift unitCore y))=a^2*ν.expect _
  simp only [row,mul_left_comm (F _) (a^2),FiniteLaw.expect_const_mul]

theorem soft_head_H (h3 : p%4=3) (ha : aNorm p≠0) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft (H F) (S F)=0 := by
  change kernelForm _ _ Ksoft (H F) (t F • coreLift unitCore)=0
  rw [map_smul,smul_eq_mul,soft_unit h3 ha,ip_comm,core_H];ring

theorem score_unit (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (F : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) linearScore F (coreLift unitCore)| ≤
      (2*(Real.sqrt p)⁻¹)*nrm (fullLaw p) F := by
  let ν := fullLaw p
  let r := (Real.sqrt (p:ℝ))⁻¹
  let A := kernelForm ν ν linearScore
  let D : Full p→ℝ := fun x=>coreLift unitCore x-1
  let O : Full p→ℝ := fun _=>1
  have e : coreLift (unitCore (p:=p))=O+D := by funext x;simp only [Pi.add_apply,O,D];ring
  have b := Positive.independent_one hp h3 w ao F
  have c := Positive.independent_full hp h3 (weilBound_of_target w p (by omega)) F D
  change |A F O|≤(r*(1609476/1000000+105*r))*nrm ν F at b
  change |A F D|≤(257*r)*nrm ν F*nrm ν D at c
  have h := small_of_prime (p:=p) hp
  have ed : nrm ν D≤10*r := unit_close hp h3 w ao
  change |A F (coreLift unitCore)|≤(2*r)*nrm ν F
  rw [e,map_add]
  apply ((abs_add_le _ _).trans (add_le_add b c)).trans
  have z := mul_le_mul_of_nonneg_left ed (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤257) h.1.le) (nrm_nonneg ν F))
  have s : (1609476/1000000:ℝ)+105*r+2570*r≤2 := by linarith only [h.2]
  nlinarith only [z,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s h.1.le) (nrm_nonneg ν F)]

theorem score_head_H (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (F : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (S F)| ≤
      (2*(Real.sqrt p)⁻¹)*nrm (fullLaw p) (H F)*nrm (fullLaw p) (S F) := by
  let ν := fullLaw p
  have ha := point_mass (show 1024≤p by omega) h3 w
  have e : nrm ν (S F)=|t F| := by
    apply (sq_eq_sq₀ (nrm_nonneg _ _) (abs_nonneg _)).mp
    rw [sq_abs];exact norm_S ha F
  change |kernelForm ν ν linearScore (H F) (t F • coreLift unitCore)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,show nrm (fullLaw p) (S F)=|t F| from e]
  exact (mul_le_mul_of_nonneg_left (score_unit hp h3 w ao (H F)) (abs_nonneg _)).trans_eq (mul_comm _ _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
