module

public import Supplement.SelectedMiddleL20PinProjectionMeans

/-! The protected core and private coordinates of the pin features of §20b. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features

open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame
open PrivatePin (Full)

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def corePart (f : Full p→ℝ) (C : CoreT (ZMod p)) :=
  pairLaw.expect fun b => f (C,b)

noncomputable def R (a : ZMod p) (h : ZMod p→ℝ) :=
  (fieldLaw p).expect fun s => chi (a-s)*h s

theorem core_F (h3 : p%4=3) (i j : Fin 4) (h : ZMod p→ℝ) (C : CoreT (ZMod p)) :
    corePart (recOp (fieldLaw p) (F i j) h) C=(1-(p:ℝ)⁻¹)*h (C.val i) := by
  change pairLaw.expect (fun b => recOp (fieldLaw p) (feature _ _) h (C,b))=_
  simp only [action,FiniteLaw.expect_mul_const,incident_mean h3]

theorem core_G (l : Fin 2) (h : ZMod p→ℝ) (C : CoreT (ZMod p)) :
    corePart (recOp (fieldLaw p) (G l) h) C=
      Real.sqrt 15*rp p*recOp (fieldLaw p) (fun D : CoreT (ZMod p) => coreZKernel D.val) h C+
        Kbar C.val*(fieldLaw p).expect h := by
  change pairLaw.expect (fun b => recOp (fieldLaw p) (feature _ _) h (C,b))=_
  simp only [action,pair_coord l (fun s => Kz s C.val*h s)]
  let d := Real.sqrt 15*rp p
  have hd : d≠0 := by
    have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
    dsimp [d,rp]; positivity
  have e (z : ZMod p) : Kz z C.val*h z=d*(coreZKernel C.val z*h z)+Kbar C.val*h z := by
    change _=d*((Kz z C.val-Kbar C.val)/d*h z)+_
    field_simp; ring
  rw [FiniteLaw.expect_congr _ e,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul]
  rfl

variable [Nonempty (CoreT (ZMod p))]

noncomputable def aNorm (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  nrm (coreLaw (F:=ZMod p)) rmass

noncomputable def k (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  (coreLaw (F:=ZMod p)).expect rmass/aNorm p

noncomputable def kPrime (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  (coreLaw (F:=ZMod p)).expect (fun C => rmass C*Kbar C.val)/aNorm p

/-- Coefficient in the mass-vector direction a/‖a‖, as a centered function of b. -/
noncomputable def privatePart (f : Full p→ℝ) :=
  center (pairLaw (F:=ZMod p)) (fun b => coreLaw.expect (fun C => rmass C*f (C,b))/aNorm p)

private theorem weighted_F (i j : Fin 4) (h : ZMod p→ℝ) (b : PairT (ZMod p)) :
    coreLaw.expect (fun C => rmass C*recOp (fieldLaw p) (F i j) h (C,b))/aNorm p =
      k p*(fieldLaw p).expect (fun s => CorePin.incident j s b*h s) := by
  unfold F; simp only [action]
  rw [weighted_coordinate i rmass (fun t C => rmass_affine (map_one _) t C) (fun s => CorePin.incident j s b*h s)]
  unfold k; ring

private theorem weighted_G (l : Fin 2) (h : ZMod p→ℝ) (b : PairT (ZMod p)) :
    coreLaw.expect (fun C => rmass C*recOp (fieldLaw p) (G l) h (C,b))/aNorm p=kPrime p*h (Completions.ends b l) := by
  unfold G; simp only [action,←mul_assoc,FiniteLaw.expect_mul_const,weighted_kernel rmass (fun t C => rmass_affine (map_one _) t C)]
  unfold kPrime; ring

theorem private_G (l : Fin 2) (h : ZMod p→ℝ) (b : PairT (ZMod p)) :
    privatePart (recOp (fieldLaw p) (G l) h) b=kPrime p*(h (Completions.ends b l)-(fieldLaw p).expect h) := by
  unfold privatePart center
  simp only [weighted_G,FiniteLaw.expect_const_mul,pair_coord]
  ring

omit [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))] in
private theorem incident_action (j : Fin 4) (h : ZMod p→ℝ) (b : PairT (ZMod p)) :
    (fieldLaw p).expect (fun s => CorePin.incident j s b*h s)=(fieldLaw p).expect h+
      sgn j*(R b.val.1 h+R b.val.2 h)+Wop h b := by
  have e (s : ZMod p) : CorePin.incident j s b*h s=(h s+sgn j*(chi (b.val.1-s)*h s+chi (b.val.2-s)*h s))+
      chi (b.val.1-s)*chi (b.val.2-s)*h s := by rw [incident_expand]; ring
  rw [FiniteLaw.expect_congr _ e]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,R]
  congr 1
  rw [fieldLaw,FiniteLaw.expect_uniform,Wop,div_eq_inv_mul]

theorem private_F (h3 : p%4=3) (i j : Fin 4) (h : ZMod p→ℝ) (b : PairT (ZMod p)) :
    privatePart (recOp (fieldLaw p) (F i j) h) b=
      k p*(sgn j*(R b.val.1 h+R b.val.2 h)+Wop h b+(p:ℝ)⁻¹*(fieldLaw p).expect h) := by
  have e : pairLaw.expect (fun b => (fieldLaw p).expect (fun s => CorePin.incident j s b*h s))=
      (1-(p:ℝ)⁻¹)*(fieldLaw p).expect h := by
    rw [Cuts.expect_comm]
    simp only [FiniteLaw.expect_mul_const,incident_mean h3,FiniteLaw.expect_const_mul]
  unfold privatePart center
  simp only [weighted_F,FiniteLaw.expect_const_mul,e,incident_action j h b]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
