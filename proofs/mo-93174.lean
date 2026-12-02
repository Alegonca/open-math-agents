import OMAStatements.S_mo_93174
import Mathlib

/-!
Proof of mo-93174 (no compact parametric family matches a prescribed vector of quantiles of
every truth).

Route.
* `level_bounded`: for a family of monotone functions `F t` (`t` in a compact set `K`), each
  tending to `1` at `+∞`, with `t ↦ F t x` continuous for every `x`, and a level `q < 1`, there is
  one real `B` beyond which no member of the family takes the value `q`. For each `t` pick `y t`
  with `q < F t (y t)`; the sets `{s | q < F s (y t)}` are open and cover `K`; a finite subcover
  gives finitely many `y t`, and by monotonicity every solution `x` of `F s x = q` lies below one
  of them.
* The truth is a shifted logistic distribution function `x ↦ sigmoid (x - c)`: smooth, strictly
  increasing, with limits `0` and `1`, and onto `(0, 1)`. Its `q j`-quantile is `z j + c` where
  `sigmoid (z j) = q j`. The shift `c` is chosen so that the first of these quantiles equals the
  bound `B` for the level `q 0`, where no member of the family takes that value.
-/

namespace OMA.P_mo_93174

open Filter Topology

theorem level_bounded {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) (F : K → ℝ → ℝ)
    (hmono : ∀ t, Monotone (F t)) (htop : ∀ t, Tendsto (F t) atTop (𝓝 1))
    (hcont : ∀ x, Continuous (fun t => F t x)) (q : ℝ) (hq : q < 1) :
    ∃ B : ℝ, ∀ t x, F t x = q → x < B := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hy : ∀ t : K, ∃ y : ℝ, q < F t y := fun t =>
    ((htop t).eventually (lt_mem_nhds hq)).exists
  choose y hy using hy
  have hopen : ∀ t : K, IsOpen {s : K | q < F s (y t)} := fun t =>
    isOpen_lt continuous_const (hcont (y t))
  have hcover : (Set.univ : Set K) ⊆ ⋃ t, {s : K | q < F s (y t)} := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, hy s⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  refine ⟨∑ t ∈ S, |y t| + 1, fun s x hx => ?_⟩
  obtain ⟨t, htS, hst⟩ : ∃ t ∈ S, q < F s (y t) := by
    have h := hS (Set.mem_univ s)
    simpa [Set.mem_iUnion] using h
  have hxy : x < y t := by
    by_contra h
    have h2 := hmono s (not_lt.mp h)
    linarith
  have h3 : y t ≤ ∑ t ∈ S, |y t| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun t => |y t|) (fun i _ => abs_nonneg _) htS)
  linarith

end OMA.P_mo_93174

theorem OMA.solution : type_of% @OMA.S_mo_93174.main := by
  intro k d hk _ q hq K _ hK F hF hcont
  have j0 : Fin k := ⟨0, hk⟩
  obtain ⟨B, hB⟩ := OMA.P_mo_93174.level_bounded K hK F (fun t => (hF t).2.1)
    (fun t => (hF t).2.2.2) hcont (q j0) (hq j0).2
  have hpre : ∀ j, ∃ z : ℝ, Real.sigmoid z = q j := fun j => by
    have h : q j ∈ Set.range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact hq j
    exact h
  choose z hz using hpre
  have hsubTop : Filter.Tendsto (fun x : ℝ => x - (B - z j0)) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-(B - z j0)) Filter.tendsto_id
  have hsubBot : Filter.Tendsto (fun x : ℝ => x - (B - z j0)) Filter.atBot Filter.atBot := by
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atBot_add_const_right Filter.atBot (-(B - z j0)) Filter.tendsto_id
  refine ⟨fun x => Real.sigmoid (x - (B - z j0)), ⟨?_, ?_, ?_, ?_⟩, ?_,
    fun j => z j + (B - z j0), fun j => ?_, ?_⟩
  · exact (contDiff_sigmoid.of_le le_top).comp (contDiff_id.sub contDiff_const)
  · exact fun a b hab => Real.sigmoid_monotone (by linarith)
  · exact Real.tendsto_sigmoid_atBot.comp hsubBot
  · exact Real.tendsto_sigmoid_atTop.comp hsubTop
  · exact fun a b hab => Real.sigmoid_strictMono (by linarith)
  · show Real.sigmoid (z j + (B - z j0) - (B - z j0)) = q j
    rw [add_sub_cancel_right]
    exact hz j
  · rintro ⟨t, ht⟩
    have h := hB t _ (ht j0)
    linarith
