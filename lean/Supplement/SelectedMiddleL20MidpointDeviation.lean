module

public import Supplement.SelectedMiddleL20PhysicalRange

/-! Center the two old-label deletions and the odd-completion deletion
interval before estimating the variance of the chamber row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]

noncomputable def character (x : Space p) : ℝ :=
  (softW (x.1.val 0) (x.1.val 1) (x.1.val 2) (x.1.val 3):ℝ)/p

noncomputable def center (q r : ℝ) : ℝ :=
  (1-12*aP q r)*((1-22*q)^2-64*q^2)

noncomputable def slope (q r : ℝ) : ℝ := 2+11*r+60*q
noncomputable def offset (q r : ℝ) : ℝ := slope q r*(16*q)+12*aP q r*(1+upsPlus q r)^2

theorem character_bound (w : WeilBound (ZMod p)) (x : Space p) : |character x|≤11*r p := by
  have hi := x.1.property.1
  have H := rootMarginal_softW_weil w (hi.ne (by decide : (0:Fin 4)≠1)) (hi.ne (by decide : (0:Fin 4)≠2))
    (hi.ne (by decide : (0:Fin 4)≠3)) (hi.ne (by decide : (1:Fin 4)≠2)) (hi.ne (by decide : (1:Fin 4)≠3))
    (hi.ne (by decide : (2:Fin 4)≠3))
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  rw [ZMod.card] at H
  rw [character,abs_div,abs_of_pos hp0,div_le_iff₀ hp0]
  refine H.trans_eq ?_
  unfold r; field_simp
  nlinarith only [Real.sq_sqrt hp0.le]

noncomputable def removed (x : Space p) : ℝ := (Even.old x.2∩Even.pool x.1).card

theorem scaled_count (h3 : p%4=3) (x : Space p) :
    (16*q p)*((Even.choices x).card:ℝ) = 1+character x+(2-16*removed x)*q p := by
  have hi := x.1.property.1
  have H := rootMarginal_signedNbhd_card (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    (JointRows.PaleyGauss.chi_neg_one h3) (hi.ne (by decide : (0:Fin 4)≠1)) (hi.ne (by decide : (0:Fin 4)≠2))
    (hi.ne (by decide : (0:Fin 4)≠3)) (hi.ne (by decide : (1:Fin 4)≠2)) (hi.ne (by decide : (1:Fin 4)≠3))
    (hi.ne (by decide : (2:Fin 4)≠3)) x.1.property.2.1 x.1.property.2.2.1 x.1.property.2.2.2.1
  rw [ZMod.card] at H
  rw [Even.count_real]
  unfold Even.pool
  rw [H]
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  unfold q character removed Even.pool; field_simp; ring

private theorem scalar {q r a u n W t s H : ℝ}
    (hq : 0≤q) (hr : 0≤r) (ha : 0≤a) (ha1 : 24*a<1) (hn : 0≤n) (hn2 : n≤2)
    (hW : |W|≤11*r) (ht : t=(1+W+(2-16*n)*q)*(1+W+(2-16*n)*q-16*q))
    (hH : t≤H) (hs : (1-24*a)*t≤ s ∧ s≤t) (hu : u=(1-12*a)*((1-22*q)^2-64*q^2)) :
    |s-u| ≤ (2+11*r+60*q)*|W|+((2+11*r+60*q)*(16*q)+12*a*H) := by
  let d := W+(16-16*n)*q
  let c := (1-22*q)^2-64*q^2
  have hb : |(16-16*n)*q|≤16*q := by
    rw [abs_mul,abs_of_nonneg hq]; apply mul_le_mul_of_nonneg_right _ hq
    rw [abs_le]; constructor <;> linarith
  have hd : |d|≤|W|+16*q := (abs_add_le _ _).trans (add_le_add le_rfl hb)
  have hfac : |2-44*q+d|≤2+11*r+60*q := by
    have H := abs_le.mp (hd.trans (add_le_add hW le_rfl))
    rw [abs_le]; constructor <;> linarith
  have hprod : |t-c|≤(2+11*r+60*q)*(|W|+16*q) := by
    rw [show t-c=d*(2-44*q+d) by rw [ht]; unfold c d; ring,abs_mul,mul_comm]
    exact mul_le_mul hfac hd (abs_nonneg _) (by positivity)
  have hg : 0≤1-12*a := by linarith
  have hg1 : 1-12*a≤1 := by linarith
  have hout : |s-(1-12*a)*t|≤12*a*H := by
    have hh := mul_le_mul_of_nonneg_left hH (show 0≤12*a by positivity)
    rw [abs_le]; constructor <;> nlinarith only [hh,hs.1,hs.2]
  have hc : |(1-12*a)*t-u|≤(2+11*r+60*q)*(|W|+16*q) := by
    rw [hu,show (1-12*a)*t-(1-12*a)*((1-22*q)^2-64*q^2)=(1-12*a)*(t-c) by unfold c; ring,
      abs_mul,abs_of_nonneg hg]
    exact ((mul_le_mul_of_nonneg_right hg1 (abs_nonneg _)).trans_eq (one_mul _)).trans hprod
  exact (abs_sub_le s ((1-12*a)*t) u).trans ((add_le_add hout hc).trans_eq (by ring))

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem pointwise (h3 : p%4=3) (hp : 4096≤p) (w : WeilBound (ZMod p)) (b : PairT (ZMod p)) (x : Space p) :
    |statistic b x-center (q p) (r p)|≤ slope (q p) (r p)*|character x|+offset (q p) (r p) := by
  let N : ℝ := (Even.choices x).card
  let T := N*(N-1)/((p:ℝ)/16)^2
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hq : 0<q p := by unfold q; positivity
  have hr : 0≤r p := by unfold r; positivity
  have ha := rootMarginal_aP_nonneg hq hr (factors hp).1
  have e : T=(16*q p*N)*(16*q p*N-16*q p) := by
    unfold T q; field_simp
  rw [show 16*q p*N=1+character x+(2-16*removed x)*q p from scaled_count h3 x] at e
  have hc : (N*(N-1))=((even x).card:ℝ) := by rw [Even.cardinal,Odd.card_offDiag_real]
  have hup : T≤(1+upsPlus (q p) (r p))^2 := by
    unfold T; rw [hc,div_le_iff₀ (by positivity)]; simpa only [mul_comm] using (even_range hp w x).2
  apply scalar hq.le hr ha (by have := (factors hp).2; linarith) (Nat.cast_nonneg _) _ (character_bound w x)
    e hup (statistic_bounds h3 hp w b x) rfl
  exact_mod_cast Even.deleted_two x

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
