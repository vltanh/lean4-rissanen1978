module

public import Rissanen1978.Basic.InformationTheory.EntropyLimit
public import Rissanen1978.Section3.Truncation
public import Mathlib.Analysis.Subadditive

/-! # The entropy of blocks of a truncated process -/

@[expose] public section

open MeasureTheory Real Filter Topology InformationTheory Finset

namespace Rissanen1978

section Pair

variable {K L : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L]
  {μ : Measure (K × L)} [IsProbabilityMeasure μ]

/-- The entropy of a pair is finite when those of its members are, and it is at most their sum. -/
theorem lawEntropy_prod_le (h1 : FiniteLawEntropy (μ.map Prod.fst))
    (h2 : FiniteLawEntropy (μ.map Prod.snd)) :
    FiniteLawEntropy μ ∧
      lawEntropy μ ≤ lawEntropy (μ.map Prod.fst) + lawEntropy (μ.map Prod.snd) := by
  obtain ⟨⟨a, b⟩⟩ : Nonempty (K × L) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  let r : K × L → Bool → K × L := fun p i ↦ if i then (p.1, b) else (a, p.2)
  let s : (Bool → K × L) → K × L := fun g ↦ ((g true).1, (g false).2)
  have hr : Measurable r := measurable_of_countable r
  have hs : Measurable s := measurable_of_countable s
  have hsr : (μ.map r).map s = μ := by
    rw [Measure.map_map hs hr]
    exact Measure.map_id
  have hP : IsProbabilityMeasure (μ.map r) := isProbabilityMeasure_map_countable r
  have : IsProbabilityMeasure (μ.map Prod.fst) := isProbabilityMeasure_map_countable _
  have : IsProbabilityMeasure (μ.map Prod.snd) := isProbabilityMeasure_map_countable _
  have ht : (μ.map r).map (fun g ↦ g true) = (μ.map Prod.fst).map fun k ↦ (k, b) := by
    rw [Measure.map_map (measurable_pi_apply _) hr,
      Measure.map_map (measurable_of_countable _) measurable_fst]
    rfl
  have hf : (μ.map r).map (fun g ↦ g false) = (μ.map Prod.snd).map fun l ↦ (a, l) := by
    rw [Measure.map_map (measurable_pi_apply _) hr,
      Measure.map_map (measurable_of_countable _) measurable_snd]
    rfl
  have ht' := lawEntropy_map_le (fun k ↦ (k, b)) h1
  have hf' := lawEntropy_map_le (fun l ↦ (a, l)) h2
  rw [← ht] at ht'
  rw [← hf] at hf'
  have h3 : ∀ i, FiniteLawEntropy ((μ.map r).map fun g ↦ g i) := fun i ↦ by
    cases i
    exacts [hf'.1, ht'.1]
  obtain ⟨h4, -, h5⟩ := equation3_5 h3
  have h6 := (dependence_nonneg_and_eq_zero_iff h3).1
  rw [h5, Fintype.sum_bool] at h6
  have h7 := lawEntropy_map_le s h4
  rw [hsr] at h7
  exact ⟨h7.1, by linarith [h7.2, ht'.2, hf'.2]⟩

end Pair

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The entropy `H_ε(e_s, …, e_{s+k-1})` of a block of `k` successive truncated values. -/
noncomputable def blockEntropy (ε : ℝ) (e : Ω → ℕ → ℝ) (P : Measure Ω) (s k : ℕ) : ℝ :=
  truncatedEntropy ε (fun ω (i : Fin k) ↦ e ω (s + i)) P

variable [IsProbabilityMeasure P] {e : Ω → ℕ → ℝ} {ε : ℝ}

theorem blockEntropy_nonneg (he : ∀ t, Measurable fun ω ↦ e ω t) (s k : ℕ) :
    0 ≤ blockEntropy ε e P s k := by
  have := isProbabilityMeasure_map_truncate_comp (P := P)
    (Measurable.of_eval fun i : Fin k ↦ he (s + i)) ε
  exact lawEntropy_nonneg _

/-- A block has at most the entropy of its two parts together. -/
theorem blockEntropy_add_le (he : ∀ t, Measurable fun ω ↦ e ω t)
    (h : ∀ t, FiniteLawEntropy (P.map fun ω ↦ round (e ω t / ε))) (s a b : ℕ) :
    blockEntropy ε e P s (a + b) ≤ blockEntropy ε e P s a + blockEntropy ε e P (s + a) b := by
  have hm : ∀ s k, Measurable fun ω (i : Fin k) ↦ e ω (s + i) := fun s k ↦
    Measurable.of_eval fun i ↦ he _
  have hf : ∀ s k, FiniteLawEntropy (P.map fun ω ↦ truncate ε fun i : Fin k ↦ e ω (s + i)) :=
    fun s k ↦ (truncatedDependence_eq (hm s k) fun i ↦ h _).1
  have hpm : Measurable fun ω ↦ ((truncate ε fun i : Fin a ↦ e ω (s + i)),
      truncate ε fun i : Fin b ↦ e ω (s + a + i)) :=
    (measurable_truncate_comp (hm s a) ε).prodMk (measurable_truncate_comp (hm (s + a) b) ε)
  have hP : IsProbabilityMeasure (P.map fun ω ↦ ((truncate ε fun i : Fin a ↦ e ω (s + i)),
      truncate ε fun i : Fin b ↦ e ω (s + a + i))) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  have h1 := lawEntropy_prod_le (μ := P.map fun ω ↦ ((truncate ε fun i : Fin a ↦ e ω (s + i)),
    truncate ε fun i : Fin b ↦ e ω (s + a + i)))
    (by rw [Measure.map_map measurable_fst hpm]; exact hf s a)
    (by rw [Measure.map_map measurable_snd hpm]; exact hf (s + a) b)
  rw [Measure.map_map measurable_fst hpm, Measure.map_map measurable_snd hpm] at h1
  have h2 := lawEntropy_map_le (fun p : (Fin a → ℤ) × (Fin b → ℤ) ↦ Fin.append p.1 p.2) h1.1
  rw [Measure.map_map (measurable_of_countable _) hpm] at h2
  refine le_trans (le_of_eq ?_) (h2.2.trans h1.2)
  rw [blockEntropy, truncatedEntropy]
  congr 2
  funext ω i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [truncate]
  · simp [truncate, add_assoc]

section Stationary

variable {T : Ω → Ω} (hT : MeasurePreserving T P P) {z : Ω → ℝ} {t₀ : ℕ}
  (hst : ∀ ω k, e ω (t₀ + k) = z (T^[k] ω))
include hT hst

omit [IsProbabilityMeasure P] in
/-- The entropy of a block of a stationary process does not depend on its place. -/
theorem blockEntropy_shift (he : ∀ t, Measurable fun ω ↦ e ω t) (j k : ℕ) :
    blockEntropy ε e P (t₀ + j) k = blockEntropy ε e P t₀ k := by
  have h1 : (fun ω ↦ truncate ε fun i : Fin k ↦ e ω (t₀ + j + i)) =
      (fun ω ↦ truncate ε fun i : Fin k ↦ e ω (t₀ + i)) ∘ T^[j] := by
    funext ω
    simp only [Function.comp_apply]
    congr 1
    funext i
    rw [add_assoc, hst, hst, add_comm j, Function.iterate_add_apply]
  rw [blockEntropy, truncatedEntropy, h1, ← Measure.map_map
    (measurable_truncate_comp (Measurable.of_eval fun i : Fin k ↦ he _) ε)
    (hT.iterate j).measurable,
    (hT.iterate j).map_eq]
  rfl

/-- For a process that is stationary from the time `t₀` on, the entropy per value of the first `N`
truncated values is, for large `N`, at most that of a block of any length `k`, up to `η`. -/
theorem eventually_blockEntropy_div_le (he : ∀ t, Measurable fun ω ↦ e ω t)
    (h : ∀ t, FiniteLawEntropy (P.map fun ω ↦ round (e ω t / ε))) {k : ℕ} (hk : k ≠ 0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, blockEntropy ε e P 0 N / N ≤ blockEntropy ε e P t₀ k / k + η := by
  have hs : Subadditive fun k ↦ blockEntropy ε e P t₀ k := fun a b ↦ by
    have h1 := blockEntropy_add_le (P := P) he h t₀ a b
    rwa [blockEntropy_shift hT hst he] at h1
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ blockEntropy ε e P t₀ k / k) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (blockEntropy_nonneg he _ _) (Nat.cast_nonneg _)⟩
  have h1 : ∀ᶠ M : ℕ in atTop, blockEntropy ε e P t₀ M / M < blockEntropy ε e P t₀ k / k + η / 2 :=
    (hs.tendsto_lim hbdd).eventually (gt_mem_nhds (by linarith [hs.lim_le_div hbdd hk]))
  have h2 : ∀ᶠ M : ℕ in atTop, blockEntropy ε e P 0 t₀ / ((M + t₀ : ℕ) : ℝ) < η / 2 :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat t₀)).eventually (gt_mem_nhds (by positivity))
  rw [← map_add_atTop_eq_nat t₀, eventually_map]
  filter_upwards [h1, h2, eventually_gt_atTop 0] with M h1 h2 hM
  have h3 := blockEntropy_add_le (P := P) he h 0 t₀ M
  rw [zero_add] at h3
  have h4 : blockEntropy ε e P t₀ M / ((M + t₀ : ℕ) : ℝ) ≤ blockEntropy ε e P t₀ M / M :=
    div_le_div_of_nonneg_left (blockEntropy_nonneg he _ _) (by exact_mod_cast hM)
      (by exact_mod_cast Nat.le_add_right _ _)
  calc blockEntropy ε e P 0 (M + t₀) / ((M + t₀ : ℕ) : ℝ)
      ≤ (blockEntropy ε e P 0 t₀ + blockEntropy ε e P t₀ M) / ((M + t₀ : ℕ) : ℝ) := by
        rw [add_comm M t₀]
        gcongr
    _ ≤ _ := by
        rw [add_div]
        linarith

end Stationary

end Rissanen1978
