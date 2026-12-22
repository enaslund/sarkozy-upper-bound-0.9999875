module

public import Supplement.SelectedMiddleCoherentLayerMatchTriangleMean

/-! Conditioning the two triangle laws on six distinct labels changes a
bounded half character mean by at most the nine deleted collision masses
and the known normalization. The remaining auxiliary dependence is constant
by translation invariance of the actual graph half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.L20Cap
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots Sarkozy.Peyre

variable {p : ℕ} [Fact p.Prime]

theorem physical_feature_mean (hp : 2^24≤p) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (b : Bool) (sc : Support × ℚ) (hs : sc∈dictionary39) (t : ZMod p) :
    |(L21.cut.halfLaw hn).expect (fun x=>rawFeature (halfFeature b sc.1) (labels x) t)|≤20/(p:ℝ) := by
  classical
  let n := L21.cut.half_nonempty hn
  let α := Tilt.Triangles.softLaw n
  let A := Tilt.Triangles.good (F:=ZMod p)
  let F := fun x=>rawFeature (halfFeature b sc.1) (labels x) t
  obtain ⟨pos,ce,gate⟩ := Tilt.Triangles.physical_half (by omega : 9<p) hn
  change 1-9*(1/(p:ℝ))≤Peyre.prob α A at gate
  have bad : |α.expect (fun x=>if A x then 0 else F x)|≤9/(p:ℝ) := by
    apply (α.abs_expect_le _).trans
    calc _ ≤ α.expect (fun x=>if A x then 0 else 1) := by
              apply α.expect_mono;intro x;by_cases h : A x
              · simp [h]
              · simpa only [h,ite_false] using rawFeature_abs _ (labels x) t
         _ = ∑ x∈univ.filter (fun x=>¬A x),α.weight x := by
              unfold FiniteLaw.expect
              rw [sum_filter];exact sum_congr rfl (fun x _=>by by_cases h : A x <;> simp [h])
         _ ≤ _ := by simpa only [ZMod.card] using Tilt.Triangles.bad_mass n
  have split : α.expect (fun x=>ind A x*F x) = α.expect F-α.expect (fun x=>if A x then 0 else F x) := by
    rw [←FiniteLaw.expect_sub]
    exact α.expect_congr (fun x=>by by_cases h : A x <;> simp [h,ind])
  have soft := soft_mean (by omega : p≠2) n b sc hs t
  change |α.expect F|≤_ at soft
  change |(L21.cut.halfLaw hn).expect F|≤_
  rw [ce,cond_expect,abs_div,abs_of_pos pos,split]
  apply (div_le_iff₀ pos).mpr
  apply (abs_sub _ _).trans ((add_le_add soft bad).trans _)
  have pc : (19:ℝ)≤p := by exact_mod_cast (show 19≤p by omega)
  have pp : 0<(p:ℝ) := by linarith only [pc]
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left gate (show 0≤20/(p:ℝ) by positivity))
  field_simp
  linarith only [pc]

theorem physical_feature_invariant (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (L : Fin 6→Bool) (t : ZMod p) :
    (L21.cut.halfLaw hn).expect (fun x=>rawFeature L (labels x) t) =
    (L21.cut.halfLaw hn).expect (fun x=>rawFeature L (labels x) 0) := by
  have tr := graphLaw_expect_affine L21.cut.halfGraph (L21.cut.half_nonempty hn) (α:=1) (by simp) t
    (fun x=>rawFeature L (labels x) t)
  have e (x : ZMod p) : t-(1*x+t)=0-x := by rw [one_mul];abel
  exact tr.symm.trans (by
    apply (L21.cut.halfLaw hn).expect_congr;intro x
    unfold rawFeature
    apply prod_congr rfl;intro i _
    change (if L i then chi (t-(1*x (L21.v i)+t)) else 1)=_
    rw [e];rfl)

theorem feature_weil (w : WeilBound (ZMod p)) (L : Fin 6→Bool)
    (hL : (univ.filter (fun i=>L i=true)).Nonempty) (x : Fin 6→ZMod p) (hx : Function.Injective x) :
    (Real.sqrt p)*|(fieldLaw p).expect (rawFeature L x)|≤5 := by
  let S := univ.filter (fun i=>L i=true)
  have e : (∑ t,rawFeature L x t)=(rootSum (S.image x):ℝ) := by
    simp only [rootSum,Int.cast_sum,map_prod,Int.cast_prod,prod_image hx.injOn]
    unfold rawFeature
    exact sum_congr rfl (fun t _=>by unfold S;rw [prod_filter];rfl)
  have bound := w (S.image x) (hL.image x)
  rw [card_image_of_injective S hx,ZMod.card] at bound
  have six : (S.card:ℝ)≤6 := by exact_mod_cast (show S.card≤6 from card_le_univ S)
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,e,abs_div,abs_of_pos pp,←mul_div_assoc]
  apply (div_le_iff₀ pp).mpr
  apply (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)).trans
  have pos := Real.sq_sqrt pp.le
  nlinarith only [pos,mul_nonneg (sub_nonneg.mpr six) pp.le]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
