/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1505_08127_lem9_bound kind=proved origin=paper
section
/- Lemma 9 (counting inequality) -/
theorem x1505_08127_lem9_bound (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (h : r ^ 3 - k ≤ k * Nat.choose k 2) :
    r ≤ k := by
  by_contra hlt
  have h1 : k + 1 ≤ r := by omega
  have hchoose : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self k).two_dvd
  have h2 : 2 * r ^ 3 ≤ 2 * k + k * (k * (k - 1)) := by
    have : 2 * (r ^ 3 - k) ≤ 2 * (k * Nat.choose k 2) := Nat.mul_le_mul_left 2 h
    have hmul : 2 * (k * Nat.choose k 2) = k * (2 * Nat.choose k 2) := by ring
    rw [hmul, hchoose] at this
    omega
  have hr3 : (k + 1) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left h1 3
  have hk3 : 2 * (k + 1) ^ 3 ≤ 2 * k + k * (k * (k - 1)) := by omega
  zify [hk] at hk3
  have hexp : 2 * ((k : ℤ) + 1) ^ 3 - (2 * (k : ℤ) + (k : ℤ) * ((k : ℤ) * ((k : ℤ) - 1))) =
      (k : ℤ) ^ 3 + 7 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2 := by ring
  have hpos : (0 : ℤ) < (k : ℤ) ^ 3 + 7 * (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2 := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    have hk2 : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
    have hk3' : (0 : ℤ) ≤ (k : ℤ) ^ 3 := pow_nonneg hk0 3
    linarith
  linarith
end

-- forge:entry x1505_08127_lem11 kind=proved origin=paper
section
/- Lemma 11 -/
theorem x1505_08127_lem11 (S T C : Type) [Fintype S] [Fintype T] (s t : ℕ) (hs : Fintype.card S = s)
    (ht : 1 ≤ t) (hT : s * (s - 1) * (t - 1) + t ≤ Fintype.card T) (c : S → T → C)
    (hrow : ∀ u : S, Function.Injective (c u)) (hcol : ∀ v : T, Function.Injective (fun u => c u v)) :
    ∃ T' : Finset T, T'.card = t ∧
      ∀ u₁ u₂ : S, ∀ v₁ ∈ T', ∀ v₂ ∈ T', c u₁ v₁ = c u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  let IsRainbow : Finset T → Prop := fun A =>
    ∀ u₁ u₂ : S, ∀ v₁ ∈ A, ∀ v₂ ∈ A, c u₁ v₁ = c u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂
  let R := Finset.univ.filter IsRainbow
  have hR_ne : R.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro _ _ _ hv; exact absurd hv (Finset.notMem_empty _)
  obtain ⟨A, hA_mem, hA_max⟩ := R.exists_max_image Finset.card hR_ne
  have hA_rb : IsRainbow A := (Finset.mem_filter.mp hA_mem).2
  -- Show t <= A.card
  have hle : t ≤ A.card := by
    -- For every x ∉ A, insert x A is not rainbow, so there exist u₁ ≠ u₂ in S and v ∈ A with c u₁ x = c u₂ v
    let bad : Finset T :=
      (Finset.univ : Finset S).biUnion fun u₁ =>
        ((Finset.univ : Finset S).erase u₁).biUnion fun u₂ =>
          A.biUnion fun v =>
            (Finset.univ : Finset T).filter fun x => c u₁ x = c u₂ v
    have hsub : (Finset.univ : Finset T) \ A ⊆ bad := by
      intro x hx
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hnot : ¬ IsRainbow (insert x A) := by
        intro hrb
        have hmem : insert x A ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩
        have hcard_le := hA_max (insert x A) hmem
        rw [Finset.card_insert_of_notMem hxA] at hcard_le
        omega
      simp only [IsRainbow, not_forall] at hnot
      obtain ⟨u₁, u₂, v₁, hv₁, v₂, hv₂, hceq, hne⟩ := hnot
      simp only [Finset.mem_insert] at hv₁ hv₂
      have hpair : ∃ u a : S, u ≠ a ∧ ∃ v ∈ A, c u x = c a v := by
        rcases hv₁ with rfl | hv₁A <;> rcases hv₂ with rfl | hv₂A
        · exfalso; exact hne ⟨hcol _ hceq, rfl⟩
        · have hu : u₁ ≠ u₂ := by
            intro h; subst h; exact hxA (hrow u₁ hceq ▸ hv₂A)
          exact ⟨u₁, u₂, hu, v₂, hv₂A, hceq⟩
        · have hu : u₂ ≠ u₁ := by
            intro h; subst h; exact hxA (hrow u₂ hceq.symm ▸ hv₁A)
          exact ⟨u₂, u₁, hu, v₁, hv₁A, hceq.symm⟩
        · exfalso; exact hne (hA_rb u₁ u₂ v₁ hv₁A v₂ hv₂A hceq)
      obtain ⟨u₁, u₂, hne_u, v, hvA, hceq⟩ := hpair
      simp only [bad, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase, Finset.mem_filter, true_and, and_true]
      exact ⟨u₁, u₂, hne_u.symm, v, hvA, hceq⟩
    have hbad_card : bad.card ≤ s * (s - 1) * A.card := by
      calc bad.card
          ≤ (Finset.univ : Finset S).sum fun u₁ =>
              (((Finset.univ : Finset S).erase u₁).biUnion fun u₂ =>
                A.biUnion fun v => (Finset.univ : Finset T).filter fun x => c u₁ x = c u₂ v).card :=
            Finset.card_biUnion_le
        _ ≤ (Finset.univ : Finset S).sum fun u₁ =>
              ((Finset.univ : Finset S).erase u₁).sum fun u₂ =>
                (A.biUnion fun v => (Finset.univ : Finset T).filter fun x => c u₁ x = c u₂ v).card := by
            apply Finset.sum_le_sum; intro u₁ _; exact Finset.card_biUnion_le
        _ ≤ (Finset.univ : Finset S).sum fun u₁ =>
              ((Finset.univ : Finset S).erase u₁).sum fun u₂ =>
                A.sum fun v => ((Finset.univ : Finset T).filter fun x => c u₁ x = c u₂ v).card := by
            apply Finset.sum_le_sum; intro u₁ _
            apply Finset.sum_le_sum; intro u₂ _; exact Finset.card_biUnion_le
        _ ≤ (Finset.univ : Finset S).sum fun u₁ =>
              ((Finset.univ : Finset S).erase u₁).sum fun u₂ =>
                A.sum fun _ => 1 := by
            apply Finset.sum_le_sum; intro u₁ _
            apply Finset.sum_le_sum; intro u₂ _
            apply Finset.sum_le_sum; intro v _
            rw [Finset.card_le_one]
            intro x₁ hx₁ x₂ hx₂
            exact hrow u₁ ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
        _ = s * (s - 1) * A.card := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hs]
            ring
    have htot : Fintype.card T ≤ bad.card + A.card := by
      have h1 : (Finset.univ : Finset T).card = ((Finset.univ : Finset T) \ A).card + A.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        omega
      have h2 := Finset.card_le_card hsub
      simp only [Finset.card_univ] at h1
      omega
    have hineq : s * (s - 1) * (t - 1) + t ≤ s * (s - 1) * A.card + A.card := by omega
    by_contra hlt
    have h1 : A.card ≤ t - 1 := by omega
    have h2 : s * (s - 1) * A.card ≤ s * (s - 1) * (t - 1) := Nat.mul_le_mul_left _ h1
    omega
  obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨T', hT'_card, fun u₁ u₂ v₁ hv₁ v₂ hv₂ => hA_rb u₁ u₂ v₁ (hT'_sub hv₁) v₂ (hT'_sub hv₂)⟩
end

-- forge:entry x1505_08127_lem9 kind=proved origin=paper
section
/- Lemma 9 -/
theorem x1505_08127_lem9 (V C : Type) [Fintype V] (r : ℕ) (hcard : r ^ 3 ≤ Fintype.card V)
    (c : V → V → C) (hprop : x1505_08127_isProper c) :
    ∃ K : Finset V, K.card = r ∧
      ∀ u₁ ∈ K, ∀ v₁ ∈ K, ∀ u₂ ∈ K, ∀ v₂ ∈ K, u₁ ≠ v₁ → u₂ ≠ v₂ → c u₁ v₁ = c u₂ v₂ →
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hr1 : 1 ≤ r := by omega
  let IsRainbow : Finset V → Prop := fun K =>
    ∀ u₁ ∈ K, ∀ v₁ ∈ K, ∀ u₂ ∈ K, ∀ v₂ ∈ K, u₁ ≠ v₁ → u₂ ≠ v₂ → c u₁ v₁ = c u₂ v₂ →
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)
  let R := Finset.univ.filter IsRainbow
  have hV_ne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h0 : Fintype.card V = 0 := by rw [← Finset.card_univ, h, Finset.card_empty]
    have hr3 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r (by omega)
    omega
  obtain ⟨v₀, _⟩ := hV_ne
  have hR_ne : R.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u₁ hu₁ v₁ hv₁ _ _ _ _ hne
    simp only [Finset.mem_singleton] at hu₁ hv₁
    exact absurd (hu₁.trans hv₁.symm) hne
  obtain ⟨K, hK_mem, hK_max⟩ := R.exists_max_image Finset.card hR_ne
  have hK_rb : IsRainbow K := (Finset.mem_filter.mp hK_mem).2
  have hK_pos : 1 ≤ K.card := by
    have h1 : ({v₀} : Finset V) ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u₁ hu₁ v₁ hv₁ _ _ _ _ hne
      simp only [Finset.mem_singleton] at hu₁ hv₁
      exact absurd (hu₁.trans hv₁.symm) hne
    have := hK_max {v₀} h1
    simpa using this
  -- Every x ∉ K has y ∈ K and distinct u, v ∈ K with c x y = c u v (and unordered {u,v})
  -- Count ordered triples (y, u, v) with y ∈ K, u, v ∈ K, u ≠ v: there are K.card * K.card * (K.card - 1),
  -- or using unordered pairs of K (size choose K.card 2): at most K.card * choose K.card 2 vertices outside K.
  have hle : r ≤ K.card := by
    let pairs := K.powersetCard 2
    let bad : Finset V :=
      K.biUnion fun y =>
        pairs.biUnion fun e =>
          (Finset.univ : Finset V).filter fun x => x ≠ y ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ c y x = c u v
    have hsub : (Finset.univ : Finset V) \ K ⊆ bad := by
      intro x hx
      have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
      have hnot : ¬ IsRainbow (insert x K) := by
        intro hrb
        have hmem : insert x K ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩
        have hcard_le := hK_max (insert x K) hmem
        rw [Finset.card_insert_of_notMem hxK] at hcard_le
        omega
      simp only [IsRainbow, not_forall] at hnot
      obtain ⟨u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂, hne1, hne2, hceq, hnotpair⟩ := hnot
      simp only [Finset.mem_insert] at hu₁ hv₁ hu₂ hv₂
      have hex : ∃ y ∈ K, ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ c y x = c u v := by
        -- By proper coloring, if both edges contain x, they share x and have same color -> equal!
        rcases hu₁ with rfl | hu₁K <;> rcases hv₁ with rfl | hv₁K
        · exact absurd rfl hne1
        · rcases hu₂ with rfl | hu₂K <;> rcases hv₂ with rfl | hv₂K
          · exact absurd rfl hne2
          · exfalso
            by_cases hvv : v₁ = v₂
            · exact hnotpair (Or.inl ⟨rfl, hvv⟩)
            · exact hprop.2 _ v₁ v₂ hne1 hne2 hvv hceq
          · exfalso
            by_cases hvv : v₁ = u₂
            · exact hnotpair (Or.inr ⟨rfl, hvv⟩)
            · exact hprop.2 _ v₁ u₂ hne1 hne2.symm hvv (by rw [hceq, hprop.1])
          · exact ⟨v₁, hv₁K, u₂, hu₂K, v₂, hv₂K, hne2, by rw [hprop.1, hceq]⟩
        · rcases hu₂ with rfl | hu₂K <;> rcases hv₂ with rfl | hv₂K
          · exact absurd rfl hne2
          · exfalso
            by_cases huu : u₁ = v₂
            · exact hnotpair (Or.inr ⟨huu, rfl⟩)
            · exact hprop.2 _ u₁ v₂ hne1.symm hne2 huu (by rw [hprop.1, hceq])
          · exfalso
            by_cases huu : u₁ = u₂
            · exact hnotpair (Or.inl ⟨huu, rfl⟩)
            · exact hprop.2 _ u₁ u₂ hne1.symm hne2.symm huu (by rw [hprop.1, hceq, hprop.1])
          · exact ⟨u₁, hu₁K, u₂, hu₂K, v₂, hv₂K, hne2, hceq⟩
        · rcases hu₂ with rfl | hu₂K <;> rcases hv₂ with rfl | hv₂K
          · exact absurd rfl hne2
          · exact ⟨v₂, hv₂K, u₁, hu₁K, v₁, hv₁K, hne1, by rw [hprop.1, hceq.symm]⟩
          · exact ⟨u₂, hu₂K, u₁, hu₁K, v₁, hv₁K, hne1, hceq.symm⟩
          · exact absurd (hK_rb u₁ hu₁K v₁ hv₁K u₂ hu₂K v₂ hv₂K hne1 hne2 hceq) hnotpair
      obtain ⟨y, hyK, u, huK, v, hvK, huv, hceq⟩ := hex
      have he_mem : ({u, v} : Finset V) ∈ pairs := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair huv⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simp only [bad, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨y, hyK, {u, v}, he_mem, fun hxy => hxK (hxy ▸ hyK), u, Finset.mem_insert_self u {v},
        v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv, hceq⟩
    have hbad_card : bad.card ≤ K.card * Nat.choose K.card 2 := by
      calc bad.card
          ≤ K.sum fun y =>
              (pairs.biUnion fun e =>
                (Finset.univ : Finset V).filter fun x => x ≠ y ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ c y x = c u v).card :=
            Finset.card_biUnion_le
        _ ≤ K.sum fun y =>
              pairs.sum fun e =>
                ((Finset.univ : Finset V).filter fun x => x ≠ y ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ c y x = c u v).card := by
            apply Finset.sum_le_sum; intro y _; exact Finset.card_biUnion_le
        _ ≤ K.sum fun _ => pairs.sum fun _ => 1 := by
            apply Finset.sum_le_sum; intro y _
            apply Finset.sum_le_sum; intro e he
            rw [Finset.card_le_one]
            intro x₁ hx₁ x₂ hx₂
            obtain ⟨hxy1, u₁, hu₁, v₁, hv₁, hne1, hceq1⟩ := (Finset.mem_filter.mp hx₁).2
            obtain ⟨hxy2, u₂, hu₂, v₂, hv₂, hne2, hceq2⟩ := (Finset.mem_filter.mp hx₂).2
            have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁ hu₂ hv₂
            have hc1 : c u₁ v₁ = c a b := by
              rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
              · exact absurd rfl hne1
              · rfl
              · exact hprop.1 _ _
              · exact absurd rfl hne1
            have hc2 : c u₂ v₂ = c a b := by
              rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
              · exact absurd rfl hne2
              · rfl
              · exact hprop.1 _ _
              · exact absurd rfl hne2
            by_contra hx12
            exact hprop.2 y x₁ x₂ hxy1.symm hxy2.symm hx12 (by rw [hceq1, hc1, ← hc2, ← hceq2])
        _ = K.card * Nat.choose K.card 2 := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one, pairs, Finset.card_powersetCard]
    have htot : Fintype.card V ≤ bad.card + K.card := by
      have h1 : (Finset.univ : Finset V).card = ((Finset.univ : Finset V) \ K).card + K.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
        omega
      have h2 := Finset.card_le_card hsub
      simp only [Finset.card_univ] at h1
      omega
    have hineq : r ^ 3 - K.card ≤ K.card * Nat.choose K.card 2 := by omega
    exact Mathlib2.x1505_08127_lem9_bound r K.card hr1 hK_pos hineq
  obtain ⟨K', hK'_sub, hK'_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨K', hK'_card, fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ =>
    hK_rb u₁ (hK'_sub hu₁) v₁ (hK'_sub hv₁) u₂ (hK'_sub hu₂) v₂ (hK'_sub hv₂)⟩
end

-- forge:entry x1103_2926_lem_trivial kind=proved origin=paper
section
/- Lemma 5.3 (trivial incidence bound) -/
theorem x1103_2926_lem_trivial (α : Type) (C₀ : ℕ) (P : Finset α) (L : Finset (Set α))
    (hpair : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ∀ S : Finset α, S ⊆ P → (∀ p ∈ S, p ∈ l₁ ∧ p ∈ l₂) → S.card ≤ C₀) :
    (x1609_06284_inc P L : ℝ) ≤ Real.sqrt ((C₀ : ℝ) * (P.card : ℝ)) * (L.card : ℝ) + (P.card : ℝ) := by
  classical
  -- Let deg(p) = |{l ∈ L : p ∈ l}|. Then I = ∑_{p ∈ P} deg(p).
  -- By Cauchy-Schwarz: (∑ deg(p))^2 ≤ |P| * ∑ deg(p)^2.
  -- And ∑ deg(p)^2 = ∑ deg(p) + ∑_{l1 ≠ l2} |{p ∈ P : p ∈ l1 ∧ p ∈ l2}| ≤ I + C₀ * |L| * (|L| - 1) ≤ I + C₀ * |L|^2.
  -- Actually: (I - |P|)^2 ≤ I^2 - |P| * I? Better:
  -- I^2 ≤ |P| * (I + C₀ * |L|^2) => (I - |P|/2)^2 ≤ |P|^2/4 + C₀*|P|*|L|^2 => I ≤ |P| + sqrt(C₀*|P|)*|L|.
  -- Even simpler: if I ≤ |P|, trivial; if I ≥ |P|, then I^2 - |P|*I ≤ C₀*|P|*|L|^2,
  -- and (I - |P|)^2 = I^2 - 2|P|I + |P|^2 ≤ I^2 - |P|I ≤ C₀*|P|*|L|^2!
  -- Taking sqrt gives I - |P| ≤ sqrt(C₀*|P|)*|L|! ONE LINE!
  set I : ℕ := x1609_06284_inc P L
  let deg : α → ℕ := fun p => (L.filter (fun l => p ∈ l)).card
  have hI_sum : I = P.sum deg := by
    simp only [I, x1609_06284_inc, deg]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hdeg_sq : P.sum (fun p => deg p * deg p) ≤ I + C₀ * L.card ^ 2 := by
    have h1 : P.sum (fun p => deg p * deg p) =
        P.sum (fun p => (L ×ˢ L).sum (fun ll => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_mul, Finset.sum_product]
      apply Finset.sum_congr rfl; intro l₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l₂ _
      split_ifs <;> simp_all
    rw [h1, Finset.sum_comm]
    have hsplit : (L ×ˢ L).sum (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) =
        ((L ×ˢ L).filter (fun ll => ll.1 = ll.2)).sum (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) +
        ((L ×ˢ L).filter (fun ll => ll.1 ≠ ll.2)).sum (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) :=
      (Finset.sum_filter_add_sum_filter_not (L ×ˢ L) (fun ll => ll.1 = ll.2) _).symm
    rw [hsplit]
    have hdiag : ((L ×ˢ L).filter (fun ll => ll.1 = ll.2)).sum
        (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) = I := by
      rw [hI_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro l₁ hl₁
      dsimp only
      rw [Finset.sum_ite_eq L l₁]
      simp [hl₁]
    have hoff : ((L ×ˢ L).filter (fun ll => ll.1 ≠ ll.2)).sum
        (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0)) ≤ C₀ * L.card ^ 2 := by
      calc ((L ×ˢ L).filter (fun ll => ll.1 ≠ ll.2)).sum
            (fun ll => P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0))
          ≤ ((L ×ˢ L).filter (fun ll => ll.1 ≠ ll.2)).sum (fun _ => C₀) := by
            apply Finset.sum_le_sum
            intro ll hll
            have hll_mem := (Finset.mem_filter.mp hll).1
            have hne : ll.1 ≠ ll.2 := (Finset.mem_filter.mp hll).2
            have hl1 : ll.1 ∈ L := (Finset.mem_product.mp hll_mem).1
            have hl2 : ll.2 ∈ L := (Finset.mem_product.mp hll_mem).2
            have hcard_eq : P.sum (fun p => if p ∈ ll.1 ∧ p ∈ ll.2 then 1 else 0) =
                (P.filter (fun p => p ∈ ll.1 ∧ p ∈ ll.2)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [hcard_eq]
            exact hpair ll.1 hl1 ll.2 hl2 hne _ (Finset.filter_subset _ P)
              (fun p hp => (Finset.mem_filter.mp hp).2)
        _ = ((L ×ˢ L).filter (fun ll => ll.1 ≠ ll.2)).card * C₀ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (L ×ˢ L).card * C₀ := Nat.mul_le_mul_right C₀ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = C₀ * L.card ^ 2 := by rw [Finset.card_product, sq, mul_comm]
    omega
  have hCS : (I : ℝ) ^ 2 ≤ (P.card : ℝ) * ((I : ℝ) + (C₀ : ℝ) * (L.card : ℝ) ^ 2) := by
    have hcs : (P.sum (fun p => (deg p : ℝ))) ^ 2 ≤ (P.card : ℝ) * P.sum (fun p => (deg p : ℝ) ^ 2) := by
      have hnn : (0 : ℝ) ≤ P.sum (fun p => P.sum (fun q => ((deg p : ℝ) - (deg q : ℝ)) ^ 2)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : P.sum (fun p => P.sum (fun q => ((deg p : ℝ) - (deg q : ℝ)) ^ 2)) =
          2 * ((P.card : ℝ) * P.sum (fun p => (deg p : ℝ) ^ 2) - (P.sum (fun p => (deg p : ℝ))) ^ 2) := by
        have h1 : ∀ p q : α, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
            (deg p : ℝ) ^ 2 - 2 * (deg p : ℝ) * (deg q : ℝ) + (deg q : ℝ) ^ 2 := fun p q => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : P.sum (fun x => 2 * (deg x : ℝ)) = 2 * P.sum (fun x => (deg x : ℝ)) :=
          (Finset.mul_sum P _ 2).symm
        rw [h2]
        ring
      linarith
    have hsum_cast : P.sum (fun p => (deg p : ℝ)) = (I : ℝ) := by
      rw [hI_sum]; push_cast; rfl
    have hsq_cast : P.sum (fun p => (deg p : ℝ) ^ 2) ≤ (I : ℝ) + (C₀ : ℝ) * (L.card : ℝ) ^ 2 := by
      have hcast : (P.sum (fun p => deg p * deg p) : ℝ) ≤ ((I + C₀ * L.card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hdeg_sq
      simpa [sq, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hcast
    rw [hsum_cast] at hcs
    calc (I : ℝ) ^ 2 ≤ (P.card : ℝ) * P.sum (fun p => (deg p : ℝ) ^ 2) := hcs
      _ ≤ (P.card : ℝ) * ((I : ℝ) + (C₀ : ℝ) * (L.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_cast (Nat.cast_nonneg _)
  by_cases hIP : (I : ℝ) ≤ (P.card : ℝ)
  · have hnn : 0 ≤ Real.sqrt ((C₀ : ℝ) * (P.card : ℝ)) * (L.card : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  · push_neg at hIP
    have hdiff_nn : 0 ≤ (I : ℝ) - (P.card : ℝ) := by linarith
    have hsq_le : ((I : ℝ) - (P.card : ℝ)) ^ 2 ≤ (Real.sqrt ((C₀ : ℝ) * (P.card : ℝ)) * (L.card : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      nlinarith
    have hrhs_nn : 0 ≤ Real.sqrt ((C₀ : ℝ) * (P.card : ℝ)) * (L.card : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    have hle := (sq_le_sq₀ hdiff_nn hrhs_nn).mp hsq_le
    linarith
end

-- forge:entry x1609_06284_lem1 kind=proved origin=paper
section
/- Lemma 1 -/
lemma x1609_06284_lem1_aux1 {F : Type} [Field F] {l₁ l₂ : Set (F × F)}
    (hl₁ : x1609_06284_isLine l₁) (hl₂ : x1609_06284_isLine l₂) (hne : l₁ ≠ l₂)
    {p₁ p₂ : F × F} (h11 : p₁ ∈ l₁) (h12 : p₁ ∈ l₂) (h21 : p₂ ∈ l₁) (h22 : p₂ ∈ l₂) :
    p₁ = p₂ := by
  by_contra hpne
  obtain ⟨a₁, b₁, c₁, hab₁, rfl⟩ := hl₁
  obtain ⟨a₂, b₂, c₂, hab₂, rfl⟩ := hl₂
  simp only [Set.mem_setOf_eq] at h11 h12 h21 h22
  have hdx : a₁ * (p₁.1 - p₂.1) + b₁ * (p₁.2 - p₂.2) = 0 := by linear_combination h11 - h21
  have hdy : a₂ * (p₁.1 - p₂.1) + b₂ * (p₁.2 - p₂.2) = 0 := by linear_combination h12 - h22
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := by
    by_cases hx : p₁.1 - p₂.1 = 0
    · have hy : p₁.2 - p₂.2 ≠ 0 := by
        intro hy0; apply hpne; ext
        · exact sub_eq_zero.mp hx
        · exact sub_eq_zero.mp hy0
      rw [hx, mul_zero, zero_add] at hdx hdy
      have hb1 : b₁ = 0 := (mul_eq_zero.mp hdx).resolve_right hy
      have hb2 : b₂ = 0 := (mul_eq_zero.mp hdy).resolve_right hy
      rw [hb1, hb2]; ring
    · have h0 : (a₁ * b₂ - a₂ * b₁) * (p₁.1 - p₂.1) = 0 := by
        linear_combination b₂ * hdx - b₁ * hdy
      exact (mul_eq_zero.mp h0).resolve_right hx
  -- Since det = 0 and (a1, b1) != (0, 0), (a2, b2) = k * (a1, b1) with k != 0, and both pass through p1, so l1 = l2!
  apply hne
  ext q
  simp only [Set.mem_setOf_eq]
  rcases hab₁ with ha₁ | hb₁
  · have ha₂ : a₂ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, sub_zero] at hdet
      have hb₂ : b₂ = 0 := (mul_eq_zero.mp hdet).resolve_left ha₁
      rcases hab₂ with h | h <;> contradiction
    constructor
    · intro hq
      have : a₁ * (a₂ * q.1 + b₂ * q.2 + c₂) = 0 := by
        linear_combination a₂ * (hq - h11) + a₁ * h12 + (q.2 - p₁.2) * hdet
      exact (mul_eq_zero.mp this).resolve_left ha₁
    · intro hq
      have : a₂ * (a₁ * q.1 + b₁ * q.2 + c₁) = 0 := by
        linear_combination a₁ * (hq - h12) + a₂ * h11 - (q.2 - p₁.2) * hdet
      exact (mul_eq_zero.mp this).resolve_left ha₂
  · have hb₂ : b₂ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub, neg_eq_zero] at hdet
      have ha₂ : a₂ = 0 := (mul_eq_zero.mp hdet).resolve_right hb₁
      rcases hab₂ with h | h <;> contradiction
    constructor
    · intro hq
      have : b₁ * (a₂ * q.1 + b₂ * q.2 + c₂) = 0 := by
        linear_combination b₂ * (hq - h11) + b₁ * h12 - (q.1 - p₁.1) * hdet
      exact (mul_eq_zero.mp this).resolve_left hb₁
    · intro hq
      have : b₂ * (a₁ * q.1 + b₁ * q.2 + c₁) = 0 := by
        linear_combination b₁ * (hq - h12) + b₂ * h11 + (q.1 - p₁.1) * hdet
      exact (mul_eq_zero.mp this).resolve_left hb₂

theorem x1609_06284_lem1 (F : Type) [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F)))
    (hL : ∀ l ∈ L, x1609_06284_isLine l) :
    (x1609_06284_inc P L : ℝ) ≤ Real.sqrt (P.card : ℝ) * (L.card : ℝ) + (P.card : ℝ) ∧
      (x1609_06284_inc P L : ℝ) ≤ (P.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ) := by
  classical
  constructor
  · have h1 := Mathlib2.x1103_2926_lem_trivial (F × F) 1 P L (fun l₁ hl₁ l₂ hl₂ hne S _ hS => by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      exact x1609_06284_lem1_aux1 (hL l₁ hl₁) (hL l₂ hl₂) hne (hS p₁ hp₁).1 (hS p₁ hp₁).2 (hS p₂ hp₂).1 (hS p₂ hp₂).2)
    simpa using h1
  · -- Dual: roles of P and L swapped! Every point p defines the set {l ∈ Set (F × F) | p ∈ l}
    let f : (F × F) → Set (Set (F × F)) := fun p => {l : Set (F × F) | p ∈ l}
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      by_contra hne
      have h1 : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
        by_contra h; push_neg at h; exact hne (Prod.ext h.1 h.2)
      rcases h1 with hx | hy
      · let l : Set (F × F) := {q | 1 * q.1 + 0 * q.2 + (-p₁.1) = 0}
        have hmem : l ∈ f p₁ := by simp [f, l]
        rw [heq] at hmem
        simp [f, l] at hmem
        exact hx (by linear_combination -hmem)
      · let l : Set (F × F) := {q | 0 * q.1 + 1 * q.2 + (-p₁.2) = 0}
        have hmem : l ∈ f p₁ := by simp [f, l]
        rw [heq] at hmem
        simp [f, l] at hmem
        exact hy (by linear_combination -hmem)
    let P' : Finset (Set (Set (F × F))) := P.image f
    have hP'_card : P'.card = P.card := Finset.card_image_of_injective P hf_inj
    have hinc_eq : x1609_06284_inc L P' = x1609_06284_inc P L := by
      simp only [x1609_06284_inc, P']
      refine Finset.card_bij (fun lp _ => (Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).2), lp.1)) ?_ ?_ ?_
      · intro lp hlp
        have hlp1 := (Finset.mem_filter.mp hlp).1
        have hlp2 := (Finset.mem_filter.mp hlp).2
        have hp_ex := Finset.mem_image.mp (Finset.mem_product.mp hlp1).2
        have hp_mem := (Classical.choose_spec hp_ex).1
        have hp_eq := (Classical.choose_spec hp_ex).2
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp_mem, (Finset.mem_product.mp hlp1).1⟩, ?_⟩
        rw [← hp_eq] at hlp2
        exact hlp2
      · intro lp₁ hlp₁ lp₂ hlp₂ heq
        have h1 := Prod.mk.inj heq
        have hp1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hlp₁).1).2)).2
        have hp2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hlp₂).1).2)).2
        exact Prod.ext h1.2 (by rw [← hp1, ← hp2, h1.1])
      · intro pl hpl
        have hpl1 := (Finset.mem_filter.mp hpl).1
        have hpl2 := (Finset.mem_filter.mp hpl).2
        have hp := (Finset.mem_product.mp hpl1).1
        have hl := (Finset.mem_product.mp hpl1).2
        refine ⟨(pl.2, f pl.1), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hl, Finset.mem_image_of_mem f hp⟩, hpl2⟩
        · apply Prod.ext
          · apply hf_inj
            have hmem : (pl.2, f pl.1) ∈ ((L ×ˢ P.image f).filter (fun ql => ql.1 ∈ ql.2)) := by
              rw [Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨hl, Finset.mem_image_of_mem f hp⟩, hpl2⟩
            exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2)).2
          · rfl
    have h2 := Mathlib2.x1103_2926_lem_trivial (Set (F × F)) 1 L P' (fun s₁ hs₁ s₂ hs₂ hne S hSL hS => by
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hs₂
      have hpne : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
      rw [Finset.card_le_one]
      intro l₁ hl₁ l₂ hl₂
      by_contra hlne
      exact hpne (x1609_06284_lem1_aux1 (hL l₁ (hSL hl₁)) (hL l₂ (hSL hl₂)) hlne
        (hS l₁ hl₁).1 (hS l₂ hl₂).1 (hS l₁ hl₁).2 (hS l₂ hl₂).2))
    rw [hinc_eq, hP'_card] at h2
    have hcomm : Real.sqrt (L.card : ℝ) * (P.card : ℝ) = (P.card : ℝ) * Real.sqrt (L.card : ℝ) := mul_comm _ _
    simpa [hcomm] using h2
end

end Mathlib2
