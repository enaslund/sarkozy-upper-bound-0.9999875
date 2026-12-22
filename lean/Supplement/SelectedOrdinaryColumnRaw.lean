module

public import Supplement.SelectedOrdinaryColumnProduct
public import Supplement.SelectedOrdinaryColumnNorm
public import Supplement.SelectedOrdinaryColumnExpansion
public import Supplement.SelectedOrdinaryBaseMatchChange
public import Sarkozy.Cuts.NormSums

/-! The two physical row masses, their centered deviations, and their signed linearization relative to hard four-pin center columns. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws
open Marginal (degree_cap)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev raw (μ : FiniteLaw (Flat p)) (d : Bool) := kone μ (Coll.rawKer (matrix d))
noncomputable def hardSum (b x : Flat p) (d : Bool) := ∑j,(ratio b x (matrix d) j-1)
noncomputable def rawPrice (d : Bool) : ℝ := if d then 13700000 else 2500000

theorem raw_linear (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ:=Base.law hp W hb
    nrm μ (fun x=>raw μ d x-1-hardSum b x d) ≤ rawPrice d/(p:ℝ) := by
  intro μ
  let r:=(√(p:ℝ))⁻¹
  let u:=fun j x=>ratio b x (matrix d) j
  let z:=(if d then (4000:ℝ) else 700)*r
  let P:=fun x=>∏j,u j x
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have z0 : 0≤z := by dsimp only [z];split <;> positivity
  have z1 : z≤1/2000 := by dsimp only [z];split <;> linarith only [r1]
  have n := linear_L2 μ u z0 z1 (show 0≤50*r by positivity) (fun x hx=>by
    have good : x∈S b := by by_contra m;exact hx (ite_eq_right m)
    intro j
    cases d with
    | false => exact (Base.match_columns hp W hb good matchSign (signs false) (fun k=>(degrees false k).le) j).2
    | true => exact (Base.column_counts_of_degrees hp W hb good (matrix true) (signs true) (degree_cap true) j).2)
    (fun j=>hard_norm hp h3 W hW hM hb (d,j))
  have hard : nrm μ (fun x=>raw μ d x-P x)≤100000/(p:ℝ) := by
    apply nrm_le_of_abs_le μ _ (by positivity)
    intro x hx
    have good : x∈S b := by by_contra m;exact hx (ite_eq_right m)
    exact Base.hard_of_degrees hp W hb good (matrix d) (signs d) (degree_cap d) (by cases d <;> decide +kernel)
  have eq : (fun x=>raw μ d x-1-hardSum b x d)=(fun x=>(raw μ d x-P x)+(P x-1-hardSum b x d)) := by funext x;ring
  rw [eq]
  apply (Cuts.nrm_add_le μ _ _).trans
  have a:=add_le_add hard n
  change nrm μ (fun x=>raw μ d x-P x)+nrm μ (fun x=>P x-1-hardSum b x d)≤_ at a
  apply a.trans
  change 100000/(p:ℝ)+68*z*(50*r)≤rawPrice d/(p:ℝ)
  dsimp only [z,rawPrice]
  rw [div_eq_mul_inv (100000:ℝ) (p:ℝ),div_eq_mul_inv _ (p:ℝ),←rr]
  split <;> nlinarith only [sq_nonneg r]

theorem norm_size (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ:=Base.law hp W hb
    nrm μ (fun x=>raw μ d x-1)≤602*(√(p:ℝ))⁻¹ := by
  intro μ
  let r:=(√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have a := raw_linear hp h3 W hW hM hb d
  have rem : rawPrice d/(p:ℝ)≤2*r := by
    rw [div_eq_mul_inv,←rr]
    have t:=mul_le_mul_of_nonneg_right (Base.rate hp) r0
    change r*r≤(1/10^7)*r at t
    dsimp only [rawPrice];split <;> nlinarith only [t,r0]
  have col : nrm μ (fun x=>hardSum b x d)≤600*r := by
    apply (Cuts.nrm_sum_le μ univ (fun j x=>ratio b x (matrix d) j-1)).trans
    calc _ ≤ ∑_j:I,50*r := sum_le_sum fun j _=>hard_norm hp h3 W hW hM hb (d,j)
         _ = _ := by simp [nsmul_eq_mul];ring
  have eq : (fun x=>raw μ d x-1)=fun x=>(raw μ d x-1-hardSum b x d)+hardSum b x d := by funext x;ring
  rw [eq]
  exact (Cuts.nrm_add_le μ _ _).trans ((add_le_add (a.trans rem) col).trans_eq (by ring))

theorem mean_size (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ:=Base.law hp W hb
    |μ.expect (raw μ d)-1|≤602*(√(p:ℝ))⁻¹ := by
  intro μ
  have H := abs_ip_le μ (fun x=>raw μ d x-1) (fun _=>1)
  simp only [ip,mul_one,FiniteLaw.expect_sub,FiniteLaw.expect_const] at H
  have u : nrm μ (fun _=>1)=1 := by simp only [nrm,ip,one_mul,FiniteLaw.expect_const,Real.sqrt_one]
  rw [u,mul_one] at H
  exact H.trans (norm_size hp h3 W hW hM hb d)

theorem hard_outer (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let μ:=Base.law hp W hb
    let ν:=Base.sites hp W hb
    nrm μ (fun x=>(raw μ true x-raw μ false x)-outerDiff ν x)≤17200000/(p:ℝ) := by
  intro μ ν
  let e := fun d x=>raw μ d x-1-hardSum b x d
  let z := fun x=>(hardSum b x true-hardSum b x false)-outerDiff ν x
  have Z : nrm μ z≤960000/(p:ℝ) := by
    apply nrm_le_of_abs_le μ _ (by positivity)
    intro x hx
    have good : x∈S b := by by_contra m;exact hx (ite_eq_right m)
    have eq : z x=∑j,((ratio b x (matrix true) j-outer ν (matrix true) x j)-
         (ratio b x (matrix false) j-outer ν (matrix false) x j)) := by
      simp only [z,hardSum,outerDiff,←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
    rw [eq]
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑_j:I,((40000/(p:ℝ))+(40000/(p:ℝ))) := sum_le_sum fun j _=>(abs_sub ..).trans
            (add_le_add (outer_close hp h3 W hb good (true,j)) (outer_close hp h3 W hb good (false,j)))
         _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
  have ee := raw_linear hp h3 W hW hM hb false
  have fe := raw_linear hp h3 W hW hM hb true
  have n : nrm μ (fun x=>e true x-e false x)≤(13700000/(p:ℝ))+(2500000/(p:ℝ)) :=
    (Cuts.nrm_sub_le μ _ _).trans (add_le_add fe ee)
  have eq : (fun x=>(raw μ true x-raw μ false x)-outerDiff ν x)=fun x=>(e true x-e false x)+z x := by
    funext x;dsimp only [e,z];ring
  rw [eq]
  apply (Cuts.nrm_add_le μ _ _).trans
  apply (add_le_add n Z).trans
  rw [div_eq_mul_inv (13700000:ℝ),div_eq_mul_inv (2500000:ℝ),div_eq_mul_inv (960000:ℝ),div_eq_mul_inv (17200000:ℝ)]
  linarith only [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
