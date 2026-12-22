module

public import Supplement.SelectedUpperRowTwinMatchTailPins

/-! Each matching column adds at most two pins, so its full cell has
at most four prescribed signs. Counting those cells gives the matching
first-moment bound in both orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.JointRows Sarkozy.Labellings Sarkozy.ExtractionK
open LayerFold (Flat)
open LayerFold.Exterior (fixed augmented)
variable {p : ℕ} [Fact p.Prime]

theorem column (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) (j : Fin 6) : |ratio b x matchSign j-1|≤12*(√(p:ℝ))⁻¹ := by
  let d := pinCount (pins b) j
  let k := (pinNY matchSign j).card
  let a := ((A b j).card:ℝ)
  let v := ((Twin.D b x matchSign j).card:ℝ)
  let R := √(p:ℝ)
  have big : (10:ℝ)^7≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (by norm_num : (10^7)^2=10^14).trans_le hp)
  have R0 : 0<R := by linarith only [big]
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have rv := mul_le_mul_of_nonneg_right big R0.le
  have old := abs_le.mp (old_counts W hb j)
  have new := LayerFold.Middle.graded W (fixed (M b) x) (augmented (M b) (pins b) x matchSign)
    (LayerFold.Exterior.augmented_signs hx (pin_signs hb) matchSign (signs false)) (LayerFold.Exterior.augmented_mem _) j
  rw [LayerFold.Exterior.count hx (pin_mem b)] at new
  have dmax : d+k≤4 := Nat.add_le_add (pin_degree hb j) ((by decide +kernel : ∀i,(pinNY matchSign i).card≤2) j)
  have four (m : ℕ) (h : m≤4) : gradedA m≤10 ∧ gradedB m≤7 ∧ (2:ℝ)^m≤16 := by
    interval_cases m <;> norm_num [gradedA,gradedB]
  have bnd := four (d+k) dmax
  have z : ((fixed (M b) x).card:ℝ)≤12 := by exact_mod_cast LayerFold.Exterior.fixed_card (cap b) x
  have ne : |(2:ℝ)^(d+k)*v-p|≤11*R := by
    apply new.trans
    linarith only [bnd.2.1,big,mul_le_mul_of_nonneg_right bnd.1 R0.le,
      mul_le_mul bnd.2.2 z (Nat.cast_nonneg _) (by norm_num)]
  have a0 : 0<a := by unfold a;exact_mod_cast (positive hp W hb j).card_pos
  have scale : 0<(2:ℝ)^d := by positivity
  change |2^k*v/a-1|≤12*R⁻¹
  rw [div_sub_one a0.ne',abs_div,abs_of_pos a0,div_le_iff₀ a0,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  apply (le_of_mul_le_mul_left (a:=2^d) _ scale)
  have o : |(2:ℝ)^d*a-p|≤25 := abs_le.mpr old
  have both : (2:ℝ)^d*|2^k*v-a|≤11*R+25 := by
    rw [←abs_of_pos scale,←abs_mul,show (2:ℝ)^d*(2^k*v-a)=(2^(d+k)*v-p)-(2^d*a-p) by rw [pow_add];ring]
    exact (abs_sub ..).trans (add_le_add ne o)
  nlinarith only [mul_le_mul_of_nonneg_right both R0.le,old.1,sq,rv,big]

private theorem prod_dev (u : Fin 6→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/1000)
    (h : ∀i,|u i-1|≤z) : |∏i,u i - 1|≤7*z := by
  have H := Star.abs_prod_one_add_sub_one_le (univ : Finset (Fin 6)) (fun i=>u i-1) (β:=z) (fun i _=>h i)
  simp only [add_sub_cancel,card_univ,Fintype.card_fin] at H
  have limit (k : ℕ) (hk : k≤5) : (1+z)^k≤(1001/1000:ℝ)^5 :=
    (pow_le_pow_left₀ (by linarith) (by linarith) k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have sum : (1+z)^5+(1+z)^4+(1+z)^3+(1+z)^2+(1+z)+1≤7 := by
    have e := limit 1 (by decide)
    rw [pow_one] at e
    linarith only [limit 5 (by decide),limit 4 (by decide),limit 3 (by decide),limit 2 (by decide),e]
  exact H.trans ((by ring : (1+z)^6-1=((1+z)^5+(1+z)^4+(1+z)^3+(1+z)^2+(1+z)+1)*z).trans_le
    (mul_le_mul_of_nonneg_right sum z0))

theorem point (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b x : Flat p} (hb : Function.Injective b)
    (hx : x∈S b) : |kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤85*(√(p:ℝ))⁻¹ := by
  let u := ratio b x matchSign
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have f : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have h := hard hp W hb hx false
  change |kone (law hp W hb) (Coll.rawKer matchSign) x-∏j,u j|≤1000/(p:ℝ) at h
  rw [div_eq_mul_inv,f] at h
  have d := prod_dev u (show 0≤12*r by positivity) (by linarith only [r1]) (column hp W hb hx)
  have a := abs_sub_le (kone (law hp W hb) (Coll.rawKer matchSign) x) (∏j,u j) 1
  nlinarith only [a,h,d,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem moments (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let μ := law hp W hb
    let K := Coll.rawKer (F:=ZMod p) matchSign
    let d := 85*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have L : nrm μ (fun x=>kone μ K x-1)≤d := nrm_le_of_abs_le _ _ (by positivity) (fun x hx=>
    point hp W hb (show x∈S b by by_contra e;exact hx (ite_eq_right e)))
  have center : cen μ (kone μ K)=cen μ (fun x=>kone μ K x-1) := by
    funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
  have ss : pinSwap matchSign=matchSign := funext fun i=>funext fun j=>(by decide +kernel : ∀i j,pinSwap matchSign i j=matchSign i j) i j
  have sym : kone' μ K=kone μ K := funext fun x=>sum_congr rfl fun y _=>congrArg (μ.weight y*·)
    (by simpa only [matrix,Bool.false_eq_true,↓reduceIte,ss] using (Fold.raw_swap_matrix (p:=p) false y x).symm)
  rw [sym,center]
  refine ⟨?_,(RowsA.nrm_cen_le ..).trans L,(RowsA.nrm_cen_le ..).trans L⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
