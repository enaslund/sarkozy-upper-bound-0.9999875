module

public import Supplement.SelectedUpperRowLayerFoldVerified

/-! Recover the physical probability of a middle label from the conditional
cross mass. Both rows share the same pre-cross counting factor, and their
global graph counts are constants independent of the middle label. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.JointRows Sarkozy.Labellings
  Sarkozy.BlockRows Sarkozy.BlockInputs
open LayerCycles (X Y chart)
variable {p : ℕ} [Fact p.Prime]

private theorem count (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (P : FiniteLaw (Fin 3→X p)) (b : X p) (hb : (nuOf P).weight b≠0)
    (inj : Function.Injective (unc (chart p b))) (s : Exterior.Sign)
    (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (H : FlatPair (pair P b) (chart p b) s)
    {a : ℝ} (ha : ∀x y,P.weight ![x,b,y]≠0→P.weight ![x,b,y]=a) :
    let μ := flatRef hp h3 W (chart p b) inj
    RowsA.mass μ (Coll.rawKer s)*a=
      ((((S (chart p b)).card:ℝ)⁻¹)^2*2^(Coll.pairSet s).card)*(nuOf P).weight b := by
  classical
  intro μ
  let Q := pair P b
  obtain ⟨q,q0,scale⟩ := scaled hp h3 W (chart p b) inj s hs Q H
  have mass := (expectation q0 scale).1
  obtain ⟨⟨x,y⟩,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s:=univ) (f:=Q.weight)
    (by rw [Q.total];exact one_ne_zero)
  have src : Q.weight (x,y)=P.weight ![(read p).symm x,b,(read p).symm y]/(nuOf P).weight b := by
    rw [show Q=pair P b from rfl,pair,map_equiv_weight,condLaw_weight _ hb]
    rfl
  have wt : Q.weight (x,y)=a/(nuOf P).weight b := by
    rw [src,ha _ _ (fun zero=>nz (by rw [src,zero,zero_div]))]
  obtain ⟨c,_,hw⟩ := H
  have mem : Pair (chart p b) s x y := by by_contra e;exact nz (by rw [show Q.weight (x,y)=_ from hw x y,ite_eq_right e])
  have k := scale x y
  rw [flat_weight hp h3 W (chart p b) inj,flat_weight hp h3 W (chart p b) inj,ite_eq_left mem.1,ite_eq_left mem.2.1,
    Coll.rawKer_indicator s hs,ite_eq_left mem.2.2,wt] at k
  change _=q at mass
  rw [mass]
  have d := congrArg (·*(nuOf P).weight b) k
  rw [mul_assoc q,div_mul_cancel₀ _ hb] at d
  simpa only [pow_two] using d.symm

noncomputable def factor (_n : TailNonempty p) : ℝ :=
  ((injLabellings (ZMod p) LayerCycles.G).card:ℝ)/((injLabellings (ZMod p) G).card:ℝ)/64

theorem factor_pos (n : TailNonempty p) : 0<factor n := by
  have f : 0<((injLabellings (ZMod p) G).card:ℝ) := by exact_mod_cast (n.one .F .L).card_pos
  have e : 0<((injLabellings (ZMod p) LayerCycles.G).card:ℝ) := by exact_mod_cast (n.one .E .L).card_pos
  unfold factor
  positivity

theorem physical_scale (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) (hf : (nuOf (F n)).weight b≠0) :
    let μ := flatRef hp h3 W (chart p b) (LayerCycles.middle_inj n b he)
    let z := fun s=>RowsA.mass μ (Coll.rawKer s)
    (nuOf (F n)).weight b*z matchSign=factor n*((nuOf (LayerCycles.E n)).weight b*z sign) := by
  classical
  intro μ z
  let E := LayerCycles.E n
  let D := F n
  let B := (((S (chart p b)).card:ℝ)⁻¹)^2
  let ce := ((injLabellings (ZMod p) LayerCycles.G).card:ℝ)
  let cf := ((injLabellings (ZMod p) G).card:ℝ)
  have ce0 : 0<ce := by unfold ce;exact_mod_cast (n.one .E .L).card_pos
  have cf0 : 0<cf := by unfold cf;exact_mod_cast (n.one .F .L).card_pos
  have inj := LayerCycles.middle_inj n b he
  obtain ⟨e,f⟩ := physical_pair h3 n b he hf
  have rowE (x y : X p) (q : E.weight ![x,b,y]≠0) : E.weight ![x,b,y]=1/ce := by
    rw [LayerCycles.row_weight n x b y] at q ⊢
    split <;> simp_all [ce]
  have rowF (x y : X p) (q : D.weight ![x,b,y]≠0) : D.weight ![x,b,y]=1/cf := by
    rw [row_weight n x b y] at q ⊢
    split <;> simp_all [cf]
  have a := count hp h3 W E b he inj matchSign (by decide +kernel) e rowE
  have d := count hp h3 W D b hf inj sign (by decide +kernel) f rowF
  rw [show (Coll.pairSet matchSign).card=12 by decide +kernel] at a
  rw [show (Coll.pairSet sign).card=18 by decide +kernel] at d
  change z matchSign*(1/ce)=B*2^12*(nuOf E).weight b at a
  change z sign*(1/cf)=B*2^18*(nuOf D).weight b at d
  change (nuOf D).weight b*z matchSign=ce/cf/64*((nuOf E).weight b*z sign)
  have ae := congrArg (·*ce) a
  have af := congrArg (·*cf) d
  simp only [mul_assoc,one_div,inv_mul_cancel₀ ce0.ne',inv_mul_cancel₀ cf0.ne',mul_one] at ae af
  rw [ae,af]
  field_simp
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
