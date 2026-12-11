/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1509_05363_ex1_4_mult kind=proved origin=conjecture
section
/- Example 1.4: complete multiplicativity of χ̃_3. -/
theorem x1509_05363_ex1_4_mult (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : x1509_05363_bccSign (a * b) = x1509_05363_bccSign a * x1509_05363_bccSign b := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  unfold x1509_05363_bccSign
  simp only [ha0, hb0, hab0, ↓reduceIte]
  have hv : padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := padicValNat.mul ha0 hb0
  have hdva : 3 ^ padicValNat 3 a ∣ a := pow_padicValNat_dvd
  have hdvb : 3 ^ padicValNat 3 b ∣ b := pow_padicValNat_dvd
  set ma := a / 3 ^ padicValNat 3 a
  set mb := b / 3 ^ padicValNat 3 b
  have ha_eq : 3 ^ padicValNat 3 a * ma = a := Nat.mul_div_cancel' hdva
  have hb_eq : 3 ^ padicValNat 3 b * mb = b := Nat.mul_div_cancel' hdvb
  have hprod : a * b / 3 ^ padicValNat 3 (a * b) = ma * mb := by
    rw [hv, pow_add]
    have heq : a * b = (3 ^ padicValNat 3 a * 3 ^ padicValNat 3 b) * (ma * mb) := by
      calc a * b = (3 ^ padicValNat 3 a * ma) * (3 ^ padicValNat 3 b * mb) := by rw [ha_eq, hb_eq]
        _ = (3 ^ padicValNat 3 a * 3 ^ padicValNat 3 b) * (ma * mb) := by ring
    rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hprod]
  have hma_ndvd : ¬ 3 ∣ ma := by
    intro h3
    have hpow : 3 ^ (padicValNat 3 a + 1) ∣ a := by
      rw [pow_succ]
      have hd : 3 ^ padicValNat 3 a * 3 ∣ 3 ^ padicValNat 3 a * ma := mul_dvd_mul_left _ h3
      rwa [ha_eq] at hd
    have hle := (padicValNat_dvd_iff_le ha0).mp hpow
    omega
  have hmb_ndvd : ¬ 3 ∣ mb := by
    intro h3
    have hpow : 3 ^ (padicValNat 3 b + 1) ∣ b := by
      rw [pow_succ]
      have hd : 3 ^ padicValNat 3 b * 3 ∣ 3 ^ padicValNat 3 b * mb := mul_dvd_mul_left _ h3
      rwa [hb_eq] at hd
    have hle := (padicValNat_dvd_iff_le hb0).mp hpow
    omega
  have hma_mod : ma % 3 = 1 ∨ ma % 3 = 2 := by
    have : ma % 3 ≠ 0 := fun h => hma_ndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmb_mod : mb % 3 = 1 ∨ mb % 3 = 2 := by
    have : mb % 3 ≠ 0 := fun h => hmb_ndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hma_mod with h1 | h1 <;> rcases hmb_mod with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2]
end

-- forge:entry x1509_05363_ex1_4_sum kind=proved origin=conjecture
section
/- Example 1.4: exact partial sum showing χ̃_3 has unbounded discrepancy. -/
theorem x1509_05363_ex1_4_sum (k : ℕ) : ∑ j ∈ Finset.Icc 1 (∑ i ∈ Finset.range (k + 1), 3 ^ i), x1509_05363_bccSign j = (k : ℤ) + 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3m : ∀ m : ℕ, 1 ≤ m → x1509_05363_bccSign (3 * m) = x1509_05363_bccSign m := by
    intro m hm
    rw [x1509_05363_ex1_4_mult 3 m (by omega) hm]
    have h3 : x1509_05363_bccSign 3 = 1 := by
      unfold x1509_05363_bccSign
      simp [padicValNat.self]
    rw [h3, one_mul]
  have h3m1 : ∀ m : ℕ, x1509_05363_bccSign (3 * m + 1) = 1 := by
    intro m
    unfold x1509_05363_bccSign
    have hne : 3 * m + 1 ≠ 0 := by omega
    have hv0 : padicValNat 3 (3 * m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    simp only [hne, hv0, pow_zero, Nat.div_one, ↓reduceIte]
    have : (3 * m + 1) % 3 = 1 := by omega
    simp [this]
  have h3m2 : ∀ m : ℕ, x1509_05363_bccSign (3 * m + 2) = -1 := by
    intro m
    unfold x1509_05363_bccSign
    have hne : 3 * m + 2 ≠ 0 := by omega
    have hv0 : padicValNat 3 (3 * m + 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    simp only [hne, hv0, pow_zero, Nat.div_one, ↓reduceIte]
    have : (3 * m + 2) % 3 = 2 := by omega
    simp [this]
  induction k with
  | zero =>
    simp [h3m1 0]
  | succ k ih =>
    set N := ∑ i ∈ Finset.range (k + 1), 3 ^ i
    have hNsucc : ∑ i ∈ Finset.range (k + 2), 3 ^ i = 3 * N + 1 := by
      have hshift : ∑ i ∈ Finset.range (k + 2), 3 ^ i = 1 + ∑ i ∈ Finset.range (k + 1), 3 ^ (i + 1) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hshift]
      have hmul3 : ∑ i ∈ Finset.range (k + 1), 3 ^ (i + 1) = 3 * N := by
        simp_rw [pow_succ, mul_comm _ 3]
        rw [← Finset.mul_sum]
      omega
    rw [hNsucc]
    have hstep : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 (3 * M + 1), x1509_05363_bccSign j =
        (∑ m ∈ Finset.Icc 1 M, x1509_05363_bccSign m) + 1 := by
      intro M
      induction M with
      | zero => simp [h3m1 0]
      | succ M ihM =>
        have hIcc : Finset.Icc 1 (3 * (M + 1) + 1) =
            insert (3 * M + 4) (insert (3 * M + 3) (insert (3 * M + 2) (Finset.Icc 1 (3 * M + 1)))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; try omega), Finset.sum_insert (by simp; try omega),
          Finset.sum_insert (by simp; try omega), ihM]
        have h4 : x1509_05363_bccSign (3 * M + 4) = 1 := by
          simpa [show 3 * M + 4 = 3 * (M + 1) + 1 by omega] using h3m1 (M + 1)
        have h3 : x1509_05363_bccSign (3 * M + 3) = x1509_05363_bccSign (M + 1) := by
          simpa [show 3 * M + 3 = 3 * (M + 1) by omega] using h3m (M + 1) (by omega)
        have h2 : x1509_05363_bccSign (3 * M + 2) = -1 := h3m2 M
        have hIccM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h4, h3, h2, hIccM, Finset.sum_insert (by simp; try omega)]
        ring
    rw [hstep N, ih]
    push_cast
    ring
end

-- forge:entry x1109_3550_diam_lt_card kind=proved origin=conjecture
section
/- Fundamental diameter bound for finite Cayley graphs (Sec. 1.1). -/
theorem x1109_3550_diam_lt_card (G : Type) [Group G] [Fintype G] (A : Set G) (hgen : Subgroup.closure A = ⊤) : x1109_3550_diamLe A (Fintype.card G - 1) := by
  classical
  let B : ℕ → Finset G := fun k => Finset.univ.filter (fun g : G => g ∈ x1109_3550_cayleyReach A k)
  have hsub : ∀ k, B k ⊆ B (k + 1) := by
    intro k g hg
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact Or.inl hg
  have h1mem : ∀ k, (1 : G) ∈ B k := by
    intro k
    induction k with
    | zero => simp [B, x1109_3550_cayleyReach]
    | succ k ih => exact hsub k ih
  have hstab : ∀ k, B (k + 1) = B k → B k = Finset.univ := by
    intro k heq
    let S : Set G := x1109_3550_cayleyReach A k
    have hmulA : ∀ x ∈ S, ∀ a ∈ A, x * a ∈ S ∧ x * a⁻¹ ∈ S := by
      intro x hx a ha
      have h1 : x * a ∈ B (k + 1) := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨x, hx, a, ha, Or.inl rfl⟩
      have h2 : x * a⁻¹ ∈ B (k + 1) := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨x, hx, a, ha, Or.inr rfl⟩
      rw [heq] at h1 h2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact ⟨h1, h2⟩
    let H : Subgroup G :=
      { carrier := { g : G | ∀ x : G, x ∈ S ↔ x * g ∈ S }
        one_mem' := fun x => by simp
        mul_mem' := fun {g1 g2} h1 h2 x => by rw [← mul_assoc, ← h2 (x * g1), h1 x]
        inv_mem' := fun {g} hg x => by
          have := hg (x * g⁻¹)
          simpa [mul_assoc] using this.symm }
    have hAH : A ⊆ (H : Set G) := by
      intro a ha x
      constructor
      · intro hx; exact (hmulA x hx a ha).1
      · intro hxa; simpa [mul_assoc] using (hmulA (x * a) hxa a ha).2
    have hHtop : H = ⊤ := eq_top_iff.mpr (by rw [← hgen]; exact (Subgroup.closure_le H).mpr hAH)
    ext g
    simp only [Finset.mem_univ, iff_true]
    have hgH : g ∈ H := by rw [hHtop]; trivial
    have h1S : (1 : G) ∈ S := by simpa [B] using h1mem k
    have hgS : g ∈ S := by simpa using (hgH 1).mp h1S
    simpa [B] using hgS
  have hgrow : ∀ k, B k = Finset.univ ∨ k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero =>
      right
      have h1 : (1 : G) ∈ B 0 := h1mem 0
      exact Finset.card_pos.mpr ⟨1, h1⟩
    | succ k ih =>
      rcases ih with htop | hcard
      · left
        exact Finset.eq_univ_iff_forall.mpr fun g => hsub k (by rw [htop]; exact Finset.mem_univ g)
      · by_cases heq : B (k + 1) = B k
        · left
          rw [heq]; exact hstab k heq
        · right
          have hlt : (B k).card < (B (k + 1)).card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub k, Ne.symm heq⟩)
          omega
  intro g
  rcases hgrow (Fintype.card G - 1) with htop | hcard
  · have : g ∈ B (Fintype.card G - 1) := by rw [htop]; exact Finset.mem_univ g
    simpa [B] using this
  · have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    have hle : (B (Fintype.card G - 1)).card ≤ Fintype.card G := Finset.card_le_univ _
    have heq_card : (B (Fintype.card G - 1)).card = Fintype.card G := by omega
    have htop : B (Fintype.card G - 1) = Finset.univ := Finset.eq_univ_of_card _ heq_card
    have : g ∈ B (Fintype.card G - 1) := by rw [htop]; exact Finset.mem_univ g
    simpa [B] using this
end

-- forge:entry x1109_3550_sym_transpositions kind=proved origin=conjecture
section
/- Standard diameter bound for Sym(n) generated by transpositions. -/
theorem x1109_3550_sym_transpositions (n : ℕ) : x1109_3550_diamLe { σ : Equiv.Perm (Fin n) | ∃ i j : Fin n, σ = Equiv.swap i j } n := by
  let T : Set (Equiv.Perm (Fin n)) := { σ : Equiv.Perm (Fin n) | ∃ i j : Fin n, σ = Equiv.swap i j }
  have haux : ∀ (k : ℕ), k ≤ n → ∀ (σ : Equiv.Perm (Fin n)),
      (∀ i : Fin n, k ≤ i.val → σ i = i) → σ ∈ x1109_3550_cayleyReach T k := by
    intro k
    induction k with
    | zero =>
      intro _ σ hfix
      have h1 : σ = 1 := by ext i; exact congrArg Fin.val (hfix i (Nat.zero_le _))
      subst h1; exact Set.mem_singleton 1
    | succ k ih =>
      intro hk σ hfix
      let j : Fin n := ⟨k, by omega⟩
      let i : Fin n := σ.symm j
      let σ' : Equiv.Perm (Fin n) := σ * Equiv.swap i j
      have hfix' : ∀ l : Fin n, k ≤ l.val → σ' l = l := by
        intro l hl
        by_cases hlj : l = j
        · subst hlj
          simp [σ', i]
        · have hlgt : k + 1 ≤ l.val := by
            have : l.val ≠ k := fun h => hlj (Fin.ext h)
            omega
          have hli : l ≠ i := by
            intro heq
            have hσl : σ l = l := hfix l hlgt
            have hσi : σ i = j := σ.apply_symm_apply j
            rw [← heq, hσl] at hσi
            exact hlj hσi
          simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]
          exact hfix l hlgt
      have hmem' : σ' ∈ x1109_3550_cayleyReach T k := ih (by omega) σ' hfix'
      right
      refine ⟨σ', hmem', Equiv.swap i j, ⟨i, j, rfl⟩, Or.inl ?_⟩
      simp [σ', mul_assoc]
  intro σ
  exact haux n (le_refl n) σ (fun i hi => absurd hi (not_le.mpr i.isLt))
end

end Mathlib2
