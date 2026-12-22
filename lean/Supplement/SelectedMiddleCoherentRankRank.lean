module

public import Supplement.SelectedMiddleCoherentOneArm
public import Supplement.SelectedMiddleL20ProtectedMass

/-! Independent-half raw score estimates using either the core or the private
coordinates as a free transform. Two rank factors differ from the identity
by a bounded multiplier acting on each side of this score operator. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
open PairTransform (rowMass_abs)

private theorem free_factor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z) (U : X→Z→ℝ) (V : Y→Z→ℝ)
    (hU : ∀ x z, |U x z| ≤ 1) {c : ℝ} (hc : 0≤c)
    (hV : ∀ F,nrm β (recOp π V F)≤c*nrm π F) (F : Z→ℝ) :
    nrm (α.product β) (recOp π (fun x z => U x.1 z*V x.2 z) F)≤c*nrm π F := by
  apply nrm_le_of_sq_le _ _ hc
  rw [nrm_sq_expect,FiniteLaw.expect_product]
  apply α.expect_le_const; intro x
  have m := nrm_mul_le π (U x) F zero_le_one (hU x)
  rw [one_mul] at m
  have h := pow_le_pow_left₀ (nrm_nonneg _ _) ((hV _).trans (mul_le_mul_of_nonneg_left m hc)) 2
  rw [nrm_sq_expect,mul_pow] at h
  apply LE.le.trans _ h
  apply le_of_eq; apply β.expect_congr; intro y; congr 1
  apply π.expect_congr; intro z; ring

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

def rawConstant (S : Support) : ℚ := if pureCore S then 9/4 else 1001/1000

theorem feature_map (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (sc) (hs : sc∈dictionary39) (s : Bool) (F : ZMod p→ℝ) :
    nrm (fullLaw p) (recOp (fieldLaw p) (feature s sc.1) F) ≤
      ((rawConstant sc.1:ℝ)*rad p)*nrm (fieldLaw p) F := by
  have ⟨h₁,h₂,hpr⟩ := support_classes sc hs
  by_cases hpure : pureCore sc.1=true
  · have hC : (coreSupport s sc.1).Nonempty := by cases s <;> assumption
    rw [rawConstant,ite_eq_left hpure]
    push_cast
    have a := free_factor pairLaw coreLaw (fieldLaw p) (pairFeature (privateSupport s sc.1))
      (coreFeature (coreSupport s sc.1)) (fun b z => abs_prod_chiRe_le (privateSupport s sc.1) ![b.val.1,b.val.2] z)
      (show 0≤(9/4)*rad p by positivity [rad_pos (p:=p)]) (core_raw hp h3 w _ hC) F
    unfold fullLaw
    rw [←nrm_prodComm (coreLaw (F:=ZMod p)) pairLaw (recOp (fieldLaw p) (feature s sc.1) F)]
    apply LE.le.trans _ a; apply le_of_eq; congr 1; funext x
    apply (fieldLaw p).expect_congr; intro z; unfold feature coreFeature pairFeature; ring
  · rw [ite_eq_right hpure] at hpr
    have hP : (privateSupport s sc.1).Nonempty := by cases s; exact hpr.2; exact hpr.1
    rw [rawConstant,ite_eq_right hpure]; push_cast
    exact free_factor coreLaw pairLaw (fieldLaw p) (coreFeature (coreSupport s sc.1))
      (pairFeature (privateSupport s sc.1)) (fun C z => abs_prod_chiRe_le (coreSupport s sc.1) C.val z)
      (show 0≤(1001/1000)*rad p by positivity [rad_pos (p:=p)]) (pair_raw hp h3 _ hP) F

theorem raw_form (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) H f g| ≤ ((62/10)*rad p)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let K := fun _ _ : Full p => (1:ℝ)
  have pos (S : Support) : 0≤(rawConstant S:ℝ)*rad p := by
    unfold rawConstant; split <;> push_cast <;> positivity [rad_pos (p:=p)]
  have price (sc) (hs : sc∈dictionary39) : |kernelForm ν ν (traceTerm K sc.1) f g| ≤
      (rawConstant sc.1:ℝ)^2*(rad p*nrm ν f*nrm ν g) := by
    have a := nrm_featureComposition ν ν (fieldLaw p) (feature true sc.1) (feature false sc.1)
      (pos sc.1) (pos sc.1) (feature_map hp h3 w sc hs true) (feature_map hp h3 w sc hs false) g
    have e : kernelForm ν ν (traceTerm K sc.1) f g=
        Real.sqrt p*ip ν f (recOp ν (fun x y => (fieldLaw p).expect (fun z => feature true sc.1 x z*feature false sc.1 y z)) g) := by
      unfold traceTerm; rw [kernelForm_smul]; congr 1
      simp only [K,one_mul,kernelForm_apply,ip,recOp,chamberTrace_core]; rfl
    rw [e,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ((abs_ip_le _ _ _).trans (mul_le_mul_of_nonneg_left a (nrm_nonneg _ _))) (Real.sqrt_nonneg _)).trans_eq
    calc _ = (Real.sqrt p*rad p)*((rawConstant sc.1:ℝ)^2*(rad p*nrm ν f*nrm ν g)) := by ring
         _ = _ := by rw [rad_sqrt,one_mul]
  have b := score_price ν K (fun S => (rawConstant S:ℝ)^2) f g price
  have n : (dictionary39.map (fun sc => |sc.2| * rawConstant sc.1^2)).sum ≤ 62/10 := by decide +kernel
  have h := Rat.cast_le (K:=ℝ) |>.mpr n
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at h
  have e : scoreTerm K=H := by funext x y; simp only [scoreTerm,K,one_mul]
  rw [e] at b
  exact b.trans ((mul_le_mul_of_nonneg_right h (by positivity [rad_pos (p:=p),nrm_nonneg ν f,nrm_nonneg ν g])).trans_eq (by ring))

omit [Nonempty (CoreT (ZMod p))] in
theorem mass_deviation (hp : 2^45≤p) (h3 : p%4=3) (w : Target.Weil) (C : CoreT (ZMod p)) :
    |rmass C-1| ≤ 23*rad p := by
  have hw := weilBound_of_target w p (by omega)
  have u := (le_abs_self (rmass C)).trans (rowMass_abs (by omega : 2^30≤p) h3 hw C)
  have l := Protected.Features.mass_lower h3 (by omega : 1024≤p) w C
  have e := (Protected.Features.Schur.Uniform.primeRange (p:=p) (show 2^24≤p by omega)).eta_formula
  change Protected.Features.eta p=2*rad p^2+11*rad p at e
  have l' : 1-23*rad p ≤ Protected.Features.aMinus p := by
    rw [Protected.Features.aMinus,e,rad_sq]
    have r := rad_small hp
    have r0 := (rad_pos (p:=p)).le
    nlinarith only [sq_nonneg (rad p),mul_nonneg r0 (sq_nonneg (rad p)),sq_nonneg (rad p^2),r0]
  apply abs_le.mpr; constructor
  · linarith only [l',l]
  · change rmass C ≤ 1+23*rad p at u
    linarith only [u]

noncomputable def rankRank (x y : Full p) := rmass x.1*rmass y.1-1

theorem rank_rank_bound (hp : 2^45≤p) (h3 : p%4=3) (w : Target.Weil) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm rankRank) f g| ≤
      (286*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let m := fun x : Full p => rmass x.1
  let d := fun x : Full p => m x-1
  let w' := weilBound_of_target w p (by omega : p≠2)
  have D (x : Full p) : |d x| ≤ 23*rad p := mass_deviation hp h3 w x.1
  have M (x : Full p) : |m x| ≤ 1+23*rad p := rowMass_abs (by omega : 2^30≤p) h3 w' x.1
  have dn (u : Full p→ℝ) := nrm_mul_le ν d u (show 0≤23*rad p by positivity [rad_pos (p:=p)]) D
  have mn (u : Full p→ℝ) := nrm_mul_le ν m u (show 0≤1+23*rad p by positivity [rad_pos (p:=p)]) M
  have e : kernelForm ν ν (scoreTerm rankRank) f g =
      kernelForm ν ν H (fun x => d x*f x) (fun y => m y*g y)+kernelForm ν ν H f (fun y => d y*g y) := by
    simp only [kernelForm_apply,←FiniteLaw.expect_add,←FiniteLaw.expect_const_mul]
    apply ν.expect_congr; intro x; apply ν.expect_congr; intro y
    dsimp only [scoreTerm,rankRank,d,m]; ring
  rw [e]
  have H := raw_form hp h3 w'
  have nn (a : Full p→ℝ) := nrm_nonneg ν a
  have cr : 0≤(62/10)*rad p := by positivity [rad_pos (p:=p)]
  have A := (H (fun x => d x*f x) (fun y => m y*g y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (dn f) cr) (mn g) (nn _) (by positivity [rad_pos (p:=p),nn f]))
  have B := (H f (fun y => d y*g y)).trans
    (mul_le_mul_of_nonneg_left (dn g) (mul_nonneg cr (nn f)))
  apply (abs_add_le _ _).trans ((add_le_add A B).trans _)
  rw [rad_sq]
  calc _ = ((62/10)*23*(2+23*rad p))*(rad p^2*nrm ν f*nrm ν g) := by ring
       _ ≤ 286*(rad p^2*nrm ν f*nrm ν g) := mul_le_mul_of_nonneg_right (by linarith only [rad_small hp]) (by positivity [nn f,nn g])
       _ = _ := by ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
