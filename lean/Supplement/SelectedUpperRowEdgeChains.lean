module

public import Supplement.SelectedUpperRowEdgeInsertion

/-! Accumulate signed-neighbourhood insertion prices before normalizing
the two middle-row laws, cancelling their common graph count. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.BlockRows Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

def spent (charge : ℕ→ℕ) (k : ℕ) : ℕ := ∑j∈range k,charge j

omit [Fact p.Prime] in
theorem through (t : ℕ→ℝ) (quote : ℕ→ℕ) (n : ℕ)
    (h : ∀j<n, t j ≤ Real.exp ((quote j:ℝ)/p)*(2*t (j+1)) ∧
      2*t (j+1)≤Real.exp ((quote j:ℝ)/p)*t j) :
    t 0≤Real.exp ((spent quote n:ℝ)/p)*(2^n*t n) ∧
    2^n*t n≤Real.exp ((spent quote n:ℝ)/p)*t 0 := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    obtain ⟨a,c⟩ := ih (fun j hj=>h j (by omega))
    obtain ⟨d,e⟩ := h n (by omega)
    rw [show spent quote (n+1)=spent quote n+quote n by simp [spent,sum_range_succ],Nat.cast_add,add_div,Real.exp_add,pow_succ]
    constructor
    · apply a.trans
      linarith only [mul_le_mul_of_nonneg_left d (show 0≤Real.exp ((spent quote n:ℝ)/p)*2^n by positivity)]
    · nlinarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ)≤2^n by positivity),
        mul_le_mul_of_nonneg_left c (Real.exp_nonneg ((quote n:ℝ)/p))]

omit [Fact p.Prime] in
theorem cancel {X : Type} (t : Bool→ℕ→X→ℝ) (pos : ∀ b k x,0≤t b k x)
    (quote : Bool→ℕ→ℕ) (n : Bool→ℕ) (common : ∀x,t true 0 x=t false 0 x)
    (step : ∀ b j,j<n b→∀x,t b j x ≤ Real.exp (((quote b j:ℕ):ℝ)/p)*(2*t b (j+1) x) ∧
        2*t b (j+1) x ≤ Real.exp (((quote b j:ℕ):ℝ)/p)*t b j x) (x z : X) :
    let C := spent (quote true) (n true)+spent (quote false) (n false)
    t true (n true) x*t false (n false) z ≤ Real.exp ((2*(C:ℝ))/p)*(t true (n true) z*t false (n false) x) := by
  intro C
  let a : Bool→ℝ := fun b=>2^(n b)
  let q := fun b=>Real.exp ((spent (quote b) (n b):ℝ)/p)
  let F := t true (n true)
  let E := t false (n false)
  have aa (b : Bool) : 0<a b := by unfold a;positivity
  have qq (b : Bool) : 0≤q b := Real.exp_nonneg _
  have H (y : X) : a true*F y≤(q true*q false)*(a false*E y) ∧
      a false*E y≤(q true*q false)*(a true*F y) := by
    have f := through (fun j=>t true j y) (quote true) (n true) (fun j h=>step true j h y)
    have e := through (fun j=>t false j y) (quote false) (n false) (fun j h=>step false j h y)
    change t true 0 y≤q true*(a true*F y) ∧ a true*F y≤q true*t true 0 y at f
    change t false 0 y≤q false*(a false*E y) ∧ a false*E y≤q false*t false 0 y at e
    rw [common] at f
    constructor
    · exact f.2.trans ((mul_le_mul_of_nonneg_left e.1 (qq true)).trans_eq (by ring))
    · exact e.2.trans ((mul_le_mul_of_nonneg_left f.1 (qq false)).trans_eq (by ring))
  have h := mul_le_mul (H x).1 (H z).2 (mul_nonneg (aa false).le (pos ..))
    (mul_nonneg (mul_nonneg (qq _) (qq _)) (mul_nonneg (aa false).le (pos ..)))
  have eq : Real.exp ((2*(C:ℝ))/p)=(q true*q false)^2 := by
    unfold q C
    rw [←Real.exp_add,←Real.exp_nat_mul,Nat.cast_add]
    congr 1;ring
  rw [eq]
  change F x*E z≤(q true*q false)^2*(F z*E x)
  apply (le_of_mul_le_mul_left (a:=a true*a false) _ (mul_pos (aa true) (aa false)))
  nlinarith only [h]

theorem normalized (f : FieldTy) (hp : 10^14≤p) (W : WeilBound (ZMod p)) (n : TailNonempty p) {ell : ℝ}
    (H : ∀x z : (Fin 3 × (toFType f).Obj × Fin 2)→ZMod p,
      let M := rowSet (Equiv.refl _) 1
      let F := fieldGraph .F (toFType f) (Fin 2)
      let E := fieldGraph .E (toFType f) (Fin 2)
      (extCount F M x:ℝ)*extCount E M z ≤ Real.exp ell*((extCount F M z:ℝ)*extCount E M x)) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl f
    let F := rowLaw2 (tailFieldLaws p n) .F rfl f
    ∀b,(nuOf E).weight b≠0 → Real.exp (-ell)≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  intro E F b hb
  let c := cTwo f
  let e := Equiv.refl (Fin 3 × (toFType f).Obj × Fin 2)
  have h20 : (2:ℝ)^20 ≤ p := by exact_mod_cast (by norm_num : 2^20 ≤ 10^14).trans hp
  have supp : GamSupported E F := (tail_upperDatumHyp p W h20 n).two0 f |>.supp
  rw [midDens_eq_ratio E F supp hb,Real.exp_neg]
  apply RowCounts.mass_bounds _ _ (Real.exp_pos _) _ b hb
  intro y z
  have rE : nuOf E=(graphLaw _ (n.two .E (toFType f))).map (fun a=>rowRead e c a 1) := by
    rw [nuOf,show E=_ from two0E_eq p n f,map_map'];rfl
  have rF : nuOf F=(graphLaw _ (n.two .F (toFType f))).map (fun a=>rowRead e c a 1) := by
    rw [nuOf,show F=_ from two0F_eq p n f,map_map'];rfl
  rw [rF,rE]
  simp only [graphLaw_map_weight_extCount _ _ (readsSet_mid e c)]
  have K := H (liftMid e c y) (liftMid e c z)
  have den : (0:ℝ)≤ ((injLabellings (ZMod p) (fieldGraph .F (toFType f) (Fin 2))).card:ℝ)⁻¹*
    ((injLabellings (ZMod p) (fieldGraph .E (toFType f) (Fin 2))).card:ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_right K den]

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
