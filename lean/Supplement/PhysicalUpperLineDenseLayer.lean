module

public import Supplement.PhysicalUpperLineDenseMixture
public import Supplement.PhysicalUpperRecordsMixture

/-! Prime and product-block laws for the dense LR and RL replacements. The
mixture uses the two ordered halves of the very same full labelling chart. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.F7Repair Rename

noncomputable def unchart (s : Bool) :=
  (Equiv.ofBijective _ (chart s)).symm

noncomputable def readPair {p : ℕ} (s : Bool) (z : (I → ZMod p) × (I → ZMod p)) (u : FullSites s) : ZMod p :=
  if u.2.2=0 then z.1 (unchart s (u.1,u.2.1)) else z.2 (unchart s (u.1,u.2.1))

private theorem unchart_site (s : Bool) (i : I) : unchart s (site s i)=i :=
  (Equiv.ofBijective _ (chart s)).symm_apply_apply i

private theorem site_unchart (s : Bool) (o) : site s (unchart s o)=o :=
  (Equiv.ofBijective _ (chart s)).apply_symm_apply o

variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem supported_half (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (x : I → ZMod p) (hx : (oldMarginal hn₂).weight x ≠ 0) :
    (fun o : V s => x (unchart s (o.1,o.2.1))) ∈ injLabellings (ZMod p) (G s) := by
  obtain ⟨y,hy,rfl⟩ := (map_weight_ne_zero _ _ _).mp hx
  have label := (graphLaw_weight_ne_zero _ hn₂ y).mp hy
  have eq : (fun o : V s => chartHalf s 0 y (unchart s (o.1,o.2.1))) =
      (fun o : V s => y (o.1,o.2.1,0)) := by
    funext o
    simp only [chartHalf,vertex,site_unchart]
  rw [eq]
  exact layer_feasible _ _ 0 y label

variable (v : Fin 3) (hp : P3 ≤ p) (hp3 : p%4=3)
  (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
  (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
  (D : ComponentEstimates v hp hp3 w hn hn₂)

/-- The corrected dense mixture is an actual prime replacement on every
changed pattern. Its two full halves are feasible and it accepts all six queries. -/
noncomputable def densePrimeLayer (φ : pattern (LineSwap.state (isRL v))) (hc : upperFate (ordinary _ φ)=.changed) :
    PrimeLayerLaw p (LineSwap.state (isRL v)) φ where
  law := (correctedMixture v hp hp3 w hn hn₂ D).map (readPair _)
  feasible y hy k := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    let Q := correctedMixture v hp hp3 w hn hn₂ D
    have left : (oldMarginal hn₂).weight z.1 ≠ 0 := by
      rw [←(correctedMixture_marginals v hp hp3 w hn hn₂ D z.1).1]
      exact fun h => hz (weight_eq_zero_of_mX Q h z.2)
    have right : (oldMarginal hn₂).weight z.2 ≠ 0 := by
      rw [←(correctedMixture_marginals v hp hp3 w hn hn₂ D z.2).2]
      exact fun h => hz (weight_eq_zero_of_mY Q h z.1)
    fin_cases k
    · exact supported_half hn₂ _ left
    · exact supported_half hn₂ _ right
  queries y hy j := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    let src := endAt _ φ false j
    let dst := endAt _ φ true j
    let i := unchart (isRL v) (src.1,src.2.1)
    let k := unchart (isRL v) (dst.1,dst.2.1)
    have lo : src = vertex (isRL v) i 0 := by
      apply Prod.ext
      · exact (congrArg Prod.fst (site_unchart (isRL v) (src.1,src.2.1))).symm
      · apply Prod.ext
        · exact (congrArg Prod.snd (site_unchart (isRL v) (src.1,src.2.1))).symm
        · rfl
    have hi : dst = vertex (isRL v) k 1 := by
      apply Prod.ext
      · exact (congrArg Prod.fst (site_unchart (isRL v) (dst.1,dst.2.1))).symm
      · apply Prod.ext
        · exact (congrArg Prod.snd (site_unchart (isRL v) (dst.1,dst.2.1))).symm
        · rfl
    change quadraticChar (ZMod p) (readPair (isRL v) z dst-readPair (isRL v) z src)=1
    have check := correctedMixture_queries v hp hp3 w hn hn₂ D φ hc hz lo hi
    rw [hi,lo]
    simpa only [readPair,vertex,Prod.mk.eta,unchart_site,show (1:Fin 2) ≠ 0 by decide,↓reduceIte] using check
  translate c y := by
    let e := LE.shift (V:=I) c
    apply map_weight_equivariant _ (readPair _) (e.prodCongr e) (LE.shift c) _ _ y
    · intro z
      let Q := correctedMixture v hp hp3 w hn hn₂ D
      have h := correctedMixture_affine v hp hp3 w hn hn₂ D 1 c (by simp) z.1 z.2
      change Q.weight (fun i => 1 * z.1 i + c, fun i => 1 * z.2 i + c) = Q.weight z at h
      change Q.weight (fun i => z.1 i + c, fun i => z.2 i + c) = Q.weight z
      simpa only [one_mul] using h
    · intro z
      funext u
      simp only [readPair,e,Equiv.prodCongr_apply,LE.shift,Equiv.coe_fn_mk]
      split <;> rfl

omit [Fact p.Prime] in
private theorem read_halves (x : FullSites s → ZMod p) :
    readPair s (chartHalf s 0 x,chartHalf s 1 x) = x := by
  funext u
  rcases u with ⟨a,b,k⟩
  fin_cases k <;> simp [readPair,chartHalf,vertex,site_unchart]

/-- The block construction below preserves exactly the physical half marginals
because each repaired prime layer does so on every half test. -/
theorem densePrimeLayer_marginals (φ : pattern (LineSwap.state (isRL v))) (hc : upperFate (ordinary _ φ)=.changed)
    (k : Fin 2) :
    ((densePrimeLayer v hp hp3 w hn hn₂ D φ hc).law.map (fun y => layerOf y k)) =
      (graphLaw _ hn₂).map (fun y => layerOf y k) := by
  let Q := correctedMixture v hp hp3 w hn hn₂ D
  have ml : margX Q = oldMarginal hn₂ := law_ext (fun x => (correctedMixture_marginals v hp hp3 w hn hn₂ D x).1)
  have mr : margY Q = oldMarginal hn₂ := law_ext (fun x => (correctedMixture_marginals v hp hp3 w hn hn₂ D x).2)
  have restore : (oldPair hn₂).map (readPair (isRL v)) = graphLaw _ hn₂ := by
    apply law_eq_of_expect
    intro f
    rw [FiniteLaw.expect_map,oldPair,FiniteLaw.expect_map]
    exact (graphLaw _ hn₂).expect_congr (fun x => congrArg f (read_halves x))
  rw [←restore]
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map,FiniteLaw.expect_map]
  change (Q.map (readPair (isRL v))).expect _ = _
  rw [FiniteLaw.expect_map,FiniteLaw.expect_map]
  let u := fun x : I → ZMod p => f (fun o => x (unchart (isRL v) o))
  fin_cases k
  · change Q.expect (fun z => u z.1) = (oldPair hn₂).expect (fun z => u z.1)
    exact (expect_fst Q u).trans ((congrArg (fun μ => FiniteLaw.expect μ u)
      (ml.trans (oldPair_marginals hn₂).1.symm)).trans (FiniteLaw.expect_map _ _ _))
  · change Q.expect (fun z => u z.2) = (oldPair hn₂).expect (fun z => u z.2)
    exact (expect_snd Q u).trans ((congrArg (fun μ => FiniteLaw.expect μ u)
      (mr.trans (oldPair_marginals hn₂).2.symm)).trans (FiniteLaw.expect_map _ _ _))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
