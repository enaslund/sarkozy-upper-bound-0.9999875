module

public import Supplement.SelectedUpperRowTwinStrict
public import Supplement.SelectedUpperRowTwinPair

/-! Both physical row masses are independently normalized and compared in the full matching marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
open LayerFold (Flat expectation)
open LayerFold.Exterior (Sign Pins fixed augmented)
open LayerFold.Marginal (Sites column principal complement active change_measure orthogonal_sum volume strict_fraction)
variable {p : ℕ} [Fact p.Prime]

section PairLaw

variable (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)

theorem scaled (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (P : FiniteLaw (Flat p × Flat p)) (H : FlatPair P b s) :
    let μ := law hp W hb
    let K := Coll.rawKer (F:=ZMod p) s
    ∃ q : ℝ, 0<q ∧ ∀ x y, μ.weight x*μ.weight y*K x y=q*P.weight (x,y) := by
  classical
  intro μ K
  obtain ⟨c,c0,wt⟩ := H
  have A0 : 0<((S b).card:ℝ) := by exact_mod_cast (strict_pos hp W hb).card_pos
  refine ⟨((S b).card:ℝ)⁻¹^2*2^(Coll.pairSet s).card/c,by positivity,?_⟩
  intro x y
  rw [wt]
  change (if x∈S b then _ else 0)*(if y∈S b then _ else 0)*Coll.rawKer s x y=_*_
  rw [Coll.rawKer_indicator s hs]
  by_cases a : x∈S b <;> by_cases d : y∈S b <;> by_cases t : Coll.Compatible s x y <;>
    simp [a,d,t,Pair,c0.ne',pow_two]

private theorem matching_weight_of_ratio (d a : ℝ) (hd : 0≤d) (ha : 1≤a)
    (point : ∀ x∈S b,|kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤d)
    (gate : 1+d≤a*(1-d)) (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (x : Flat p) :
    (law hp W hb).weight x ≤ a*(Thin.left P).weight x := by
  let μ := law hp W hb
  let K := Coll.rawKer (F:=ZMod p) matchSign
  have signs : ∀i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := by decide +kernel
  obtain ⟨q,q0,h⟩ := scaled hp W hb matchSign signs P H
  have mass := (expectation q0 h).1
  change RowsA.mass μ K=q at mass
  have dev : ∀ x,μ.weight x≠0 → |kone μ K x-1|≤d :=
    fun x hx=>point x (by by_contra e; exact hx (ite_eq_right e))
  have hi : q≤1+d := by
    have n := nrm_le_of_abs_le μ _ hd dev
    have e := (Cuts.abs_expect_le_nrm μ _).trans n
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,←kf_one_one,←RowsA.mass,mass] at e
    linarith only [(abs_le.mp e).2]
  have left : q*(Thin.left P).weight x=μ.weight x*kone μ K x := by
    rw [Thin.left_weight,mul_sum,kone,mul_sum]
    exact sum_congr rfl fun y _=>by rw [←h];ring
  by_cases z : μ.weight x=0
  · change μ.weight x≤_;rw [z];exact mul_nonneg (by linarith) ((Thin.left P).nonneg _)
  have low := (abs_le.mp (dev x z)).1
  have price : q ≤ a*kone μ K x := hi.trans (gate.trans (mul_le_mul_of_nonneg_left (by linarith only [low]) (by linarith)))
  have t := mul_le_mul_of_nonneg_left price (μ.nonneg x)
  apply (le_of_mul_le_mul_left (a:=q) _ q0)
  linarith only [t,congrArg (a*·) left]

theorem matching_norm_of_ratio (d a : ℝ) (hd : 0≤d) (ha : 1≤a)
    (point : ∀ x∈S b,|kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤d)
    (gate : 1+d≤a*(1-d)) (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (law hp W hb) f ≤ a*nrm (Thin.left P) f := by
  let μ := law hp W hb
  let ν := Thin.left P
  have h := sum_le_sum (s:=univ) (fun x _=>mul_le_mul_of_nonneg_right (matching_weight_of_ratio hp W hb d a hd ha point gate P H x) (sq_nonneg (f x)))
  simp_rw [mul_assoc] at h
  rw [←mul_sum] at h
  have t (ρ : FiniteLaw (Flat p)) : nrm ρ f ^2=∑ x,ρ.weight x*f x^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  rw [←t μ,←t ν] at h
  have aa : a≤a^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤a)]
  apply (sq_le_sq₀ (FiveType.nrm_nonneg μ f) (mul_nonneg (by linarith) (FiveType.nrm_nonneg ν f))).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right aa (sq_nonneg _))

theorem matching_norm (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (law hp W hb) f ≤ (1001/1000)*nrm (Thin.left P) f := by
  apply matching_norm_of_ratio hp W hb (1500*(√(p:ℝ))⁻¹) _ (by positivity) (by norm_num)
    (fun _ hx=>point hp W hb hx false) _ P H f
  linarith only [RowFoldE.inv_sqrt_le hp]

end PairLaw

private theorem densities {X : Type*} [Fintype X] (μ : FiniteLaw X) (f e : X→ℝ) {r : ℝ}
    (r0 : 0≤r) (r1 : r≤1/10000000) (hf : |μ.expect f - 1|≤1500*r)
    (he : |μ.expect e - 1|≤1500*r) (cf : nrm μ (cen μ f)≤1500*r)
    (df : nrm μ (cen μ (fun x=>f x-e x))≤58*r) :
    nrm μ (fun x=>f x/(μ.expect f) - e x/(μ.expect e)) ≤ 60*r := by
  let F := μ.expect f
  let E := μ.expect e
  have f0 : 99/100≤F := by linarith only [(abs_le.mp hf).1,r1]
  have e0 : 99/100≤E := by linarith only [(abs_le.mp he).1,r1]
  have fp : 0<F := (by norm_num : (0:ℝ)<99/100).trans_le f0
  have ep : 0<E := (by norm_num : (0:ℝ)<99/100).trans_le e0
  have z : |E⁻¹| ≤ 102/100 := by rw [abs_of_pos (inv_pos.mpr ep),←one_div,div_le_iff₀ ep];linarith only [e0]
  have w : |F⁻¹-E⁻¹|≤4000*r := by
    rw [show F⁻¹-E⁻¹=(E-F)/(F*E) by field_simp,abs_div,abs_of_pos (mul_pos fp ep),div_le_iff₀ (mul_pos fp ep)]
    have a := abs_sub (E-1) (F-1)
    have c := mul_le_mul f0 e0 (by norm_num) fp.le
    have h := mul_le_mul_of_nonneg_left c (show 0≤4000*r by positivity)
    rw [sub_sub_sub_cancel_right] at a
    change |E-1|≤1500*r at he
    change |F-1|≤1500*r at hf
    linarith only [a,he,hf,h,r0]
  have eq : (fun x=>f x/(μ.expect f)-e x/(μ.expect e))=
      (fun x=>E⁻¹*cen μ (fun x=>f x-e x) x+(F⁻¹-E⁻¹)*cen μ f x) := by
    funext x
    simp only [cen,FiniteLaw.expect_sub]
    change f x/F-e x/E=E⁻¹*((f x-e x)-(F-E))+(F⁻¹-E⁻¹)*(f x-F)
    field_simp
    ring
  rw [eq]
  apply (Cuts.nrm_add_le ..).trans
  rw [Cuts.nrm_smul,Cuts.nrm_smul]
  have h := mul_le_mul z df (FiveType.nrm_nonneg ..) (by norm_num)
  have g := mul_le_mul w cf (FiveType.nrm_nonneg ..) (by positivity)
  change |E⁻¹| * nrm μ (cen μ (fun x=>f x-e x))+|F⁻¹-E⁻¹| * nrm μ (cen μ f)≤60*r
  nlinarith only [h,g,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem form (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (P Q : FiniteLaw (Flat p×Flat p))
    (E : FlatPair P b matchSign) (F : FlatPair Q b sign) (g : Flat p→ℝ) :
    |Q.expect (fun z=>g z.1)-P.expect (fun z=>g z.1)| ≤
      (61*(√(p:ℝ))⁻¹)*nrm (Thin.left P) g := by
  let μ := law hp W hb
  let R := fun s=>kone μ (Coll.rawKer s)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have pointwise (d : Bool) : nrm μ (fun x=>R (matrix d) x-1)≤1500*r := by
    apply nrm_le_of_abs_le _ _ (by positivity)
    intro x mem
    exact point hp W hb (show x∈S b by by_contra e; exact mem (ite_eq_right e)) d
  have mass (d : Bool) : |μ.expect (R (matrix d))-1|≤1500*r := by
    rw [←μ.expect_const 1,←FiniteLaw.expect_sub]
    exact (Cuts.abs_expect_le_nrm ..).trans (pointwise d)
  have cf : nrm μ (cen μ (R sign))≤1500*r := by
    have eq : cen μ (R sign)=cen μ (fun x=>R sign x-1) := by
      funext x
      simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const];ring
    rw [eq]
    exact (RowsA.nrm_cen_le ..).trans (pointwise true)
  have D := densities μ (R sign) (R matchSign) r0 (RowFoldE.inv_sqrt_le hp) (mass true) (mass false) cf (center_bound hp h3 W hb)
  have eq (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
      (L : FiniteLaw (Flat p×Flat p)) (hL : FlatPair L b s) :
      L.expect (fun z=>g z.1)=ip μ g (fun x=>R s x/μ.expect (R s)) := by
    obtain ⟨q,q0,H⟩ := scaled hp W hb s hs L hL
    have e := (expectation q0 H).2 g (fun _=>1)
    rw [RowsA.mass,kf_one_one,kf_one_right] at e
    simp only [mul_one] at e
    rw [←e]
    change ip μ g (R s)/(μ.expect (R s))=_
    unfold ip
    rw [div_eq_mul_inv,←FiniteLaw.expect_mul_const]
    exact μ.expect_congr fun x=>by ring
  rw [eq sign (by decide +kernel) Q F,eq matchSign (by decide +kernel) P E]
  let d := fun x=>R sign x/μ.expect (R sign)-R matchSign x/μ.expect (R matchSign)
  have id : ip μ g (fun x=>R sign x/μ.expect (R sign))-
      ip μ g (fun x=>R matchSign x/μ.expect (R matchSign))=ip μ g d := by
    unfold ip d
    rw [←FiniteLaw.expect_sub]
    exact μ.expect_congr fun x=>by ring
  rw [id]
  apply (abs_ip_le μ g d).trans
  have h := mul_le_mul (matching_norm hp W hb P E g) D (FiveType.nrm_nonneg ..)
    (mul_nonneg (by norm_num) (FiveType.nrm_nonneg ..))
  change _ ≤61*r*nrm (Thin.left P) g
  linarith only [h,mul_nonneg r0 (FiveType.nrm_nonneg (Thin.left P) g)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
