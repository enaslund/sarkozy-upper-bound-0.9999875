module

public import Supplement.SelectedUpperRowPathDegrees

/-! Count the compatible triples before and after conditioning on internal
distinctness. This controls the raw marginal for both path orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

noncomputable def accepted (b x : Y p) (D : Fin 3→Fin 3→ℤ) (y : Y p) :=
  ∏ j,FoldProduct.mark (y j∈targets b x D j)

theorem accepted_eq (b x : Y p) (D : Fin 3→Fin 3→ℤ) (y : Y p) :
    accepted b x D y=FoldProduct.mark (∀ j,y j∈targets b x D j) := by
  classical
  by_cases h : ∀ j,y j∈targets b x D j
  · simp [accepted,FoldProduct.mark,h]
  · obtain ⟨j,n⟩ := not_forall.mp h
    rw [accepted,prod_eq_zero (mem_univ j) (show FoldProduct.mark (y j∈targets b x D j)=0 by simp [FoldProduct.mark,n])]
    simp [FoldProduct.mark,h]

private theorem accepted_iff (h3 : p%4=3) (b x y : Y p) (s rev : Bool) (hy : y∈support b) :
    (∀ j,y j∈targets b x (orient s rev) j) ↔ Coll.Compatible (orient s rev) x y := by
  let D := orient s rev
  have h (j : Fin 3) := target_mem h3 b x D (orient_signs s rev) j (y j)
  constructor
  · intro k
    exact ⟨fun i j=>((h j).mp (k j)).2.1 i,
      fun e he=>((h e.2).mp (k e.2)).2.2 e.1 (mem_filter.mp he).2⟩
  · intro k j
    exact (h j).mpr ⟨(mem_filter.mp hy).2.2 j,fun i=>k.1 i j,
      fun i hi=>k.2 (i,j) (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

theorem raw_accepted (h3 : p%4=3) (b x y : Y p) (s rev : Bool) (hy : y∈support b) :
    Coll.rawKer (orient s rev) x y=(2:ℝ)^(Coll.pairSet (orient s rev)).card*accepted b x (orient s rev) y := by
  rw [accepted_eq,Coll.rawKer_indicator _ (orient_signs s rev),FoldProduct.mark]
  simp only [accepted_iff h3 b x y s rev hy]
  split <;> simp

private theorem cube_gate {r : ℝ} (hr : 0≤r) (h : r≤1/10000000) :
    1-30*r≤(1-7*r)^3 ∧ (1+7*r)^3≤1+30*r := by
  have r2 := mul_le_mul_of_nonneg_right h hr
  have r3 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  constructor <;> nlinarith only [r2,r3,sq_nonneg r,pow_nonneg hr 3,hr]

theorem iid_accepted (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p)
    (hb : Function.Injective b) (hx : x∈support b) (s rev : Bool) :
    let D := orient s rev
    let r := (√(p:ℝ))⁻¹
    let v := (2:ℝ)^(Coll.pairSet D).card*(iid hp h3 W b).expect (accepted b x D)
    1-30*r≤v ∧ v≤1+30*r := by
  intro D r v
  let f (j : Fin 3) := (2:ℝ)^(pinNY D j).card*((targets b x D j).card/(allowed b j).card)
  have fact : v=∏ j,f j := by
    change (2:ℝ)^(Coll.pairSet D).card* (blockLaw _).expect (fun y=>∏j,FoldProduct.mark (y j∈targets b x D j))=_
    rw [expect_blockLaw_prod (coord hp h3 W b) (fun j u=>FoldProduct.mark (u∈targets b x D j))]
    simp only [D,prob_site hp h3 W b x s rev]
    rw [edge_count s rev,Fin.sum_univ_three,Fin.prod_univ_three,Fin.prod_univ_three,pow_add,pow_add]
    dsimp only [f]; ring
  rw [fact]
  have h (j : Fin 3) : 1-7*r≤f j ∧ f j≤1+7*r := by
    simpa only [f,mul_div_assoc] using scaled_site hp h3 W b x hb hx s rev j
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr0 : 0≤r := by dsimp only [r]; positivity
  have hp0 : 0≤1-7*r := by linarith
  have low := prod_le_prod₀ (s:=univ) (f:=fun _ : Fin 3=>1-7*r) (g:=f) (fun _ _=>hp0) (fun j _=>(h j).1)
  have high := prod_le_prod₀ (s:=univ) (f:=f) (g:=fun _ : Fin 3=>1+7*r) (fun j _=>hp0.trans (h j).1) (fun j _=>(h j).2)
  simp only [prod_const,card_univ,Fintype.card_fin] at low high
  exact ⟨(cube_gate hr0 hr).1.trans low,high.trans (cube_gate hr0 hr).2⟩

private theorem condition_gate {r Z u v a : ℝ} (hr : 0≤r) (h : r≤1/10000000)
    (hZ : 1-15*r^2≤Z ∧ Z≤1) (hZ0 : 0<Z) (hu : 1-30*r≤a*u ∧ a*u≤1+30*r)
    (hl : u-v≤1-Z) (hv : v≤u) (ha : 0≤a ∧ a≤32) :
    1-50*r≤a*v/Z ∧ a*v/Z≤1+50*r := by
  have r2 := mul_le_mul_of_nonneg_right h hr
  have r3 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  constructor
  · rw [le_div_iff₀ hZ0]
    have low := mul_le_mul_of_nonneg_left hl ha.1
    have cost := mul_le_mul_of_nonneg_right ha.2 (by linarith : 0≤1-Z)
    have z := mul_le_mul_of_nonneg_left hZ.2 (by linarith : 0≤1-50*r)
    nlinarith only [low,cost,z,hZ.1,hu.1,r2,hr]
  · rw [div_le_iff₀ hZ0]
    have z := mul_le_mul_of_nonneg_left hZ.1 (by linarith : 0≤1+50*r)
    nlinarith only [z,hu.2,mul_le_mul_of_nonneg_left hv ha.1,r2,r3,hr]

theorem raw_row (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p)
    (hb : Function.Injective b) (hx : x∈support b) (s rev : Bool) :
    let r := (√(p:ℝ))⁻¹
    |(ref hp h3 W b).expect (Coll.rawKer (orient s rev) x)-1|≤50*r := by
  intro r
  let D := orient s rev
  let μ := iid hp h3 W b
  let I := fun y : Y p=>y∈support b
  let a := (2:ℝ)^(Coll.pairSet D).card
  let L := accepted b x D
  let Z := prob μ I
  have E : (ref hp h3 W b).expect (Coll.rawKer D x) = a*μ.expect (fun y=>ind I y*L y)/Z := by
    rw [reference_cond]
    rw [cond_expect_congr _ _ (fun y hy=>raw_accepted h3 b x y s rev hy),cond_expect]
    congr 1
    rw [←FiniteLaw.expect_const_mul]
    exact μ.expect_congr (fun y=>by dsimp only [L,a]; ring)
  have L01 (y) : 0≤L y ∧ L y≤1 := by
    dsimp only [L];rw [accepted_eq,FoldProduct.mark]; split <;> norm_num
  have z1 : Z≤1 := μ.expect_le_const (fun y=>by unfold ind;split <;> norm_num)
  have loss : μ.expect L-μ.expect (fun y=>ind I y*L y)≤1-Z := by
    change _≤1-μ.expect (ind I)
    rw [←FiniteLaw.expect_sub,←μ.expect_const 1,←FiniteLaw.expect_sub]
    apply μ.expect_mono; intro y
    unfold ind;split <;> simp_all
  have sub : μ.expect (fun y=>ind I y*L y)≤μ.expect L := by
    apply μ.expect_mono; intro y; unfold ind; split <;> simp [L01]
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have id : r^2=(p:ℝ)⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt pp.le]
  have z0 := reference_mass hp h3 W b
  have zlow : 1-15*r^2≤Z := by simpa only [id,div_eq_mul_inv,Z,μ,I] using z0
  have ha : a≤32 := by change (2:ℝ)^(Coll.pairSet (orient s rev)).card≤32; exact_mod_cast edge_limit s rev
  have h := condition_gate (show 0≤r by dsimp only [r]; positivity) (RowFoldE.inv_sqrt_le hp)
    ⟨zlow,z1⟩ (reference_pos hp h3 W b) (iid_accepted hp h3 W b x hb hx s rev)
    loss sub ⟨by positivity,ha⟩
  rw [E,abs_le]; exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
