/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2612_10608_lem3_2 kind=proved origin=paper
section
/- Lemma 3.2 -/
theorem x2612_10608_lem3_2 {K : Type} [Field K] (r N : ℕ) (hr : 3 ≤ r) (hr_odd : Odd r)
    (hN : 0 < N ∧ Even N) (hNmod : (N : ℤ) ≡ ((r : ℤ) ^ 2 - (r : ℤ)) [ZMOD ((r : ℤ) ^ 3 + 1)])
    (z : K) (hz1 : z ≠ 1) (hz : z ^ ((r ^ 3 + 1) / 2) = -1) :
    (z ^ (r ^ 2 - r + 1)) ^ (r + 1) = 1 ∧ (z ^ (r ^ 2 - r + 1)) ^ ((r + 1) / 2) = -1 ∧
      x2612_10608_P N z = (z - z ^ (r ^ 2 - r + 1)) ^ 2 / (z ^ (r ^ 2 - r + 1) * (z - 1) ^ 2) := by
  have hr3 : 27 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
  have hz0 : z ≠ 0 := by
    intro h0; subst h0
    have hpos : (r ^ 3 + 1) / 2 ≠ 0 := by omega
    rw [zero_pow hpos] at hz
    exact zero_ne_one (by linear_combination -hz)
  have hM : z ^ (r ^ 3 + 1) = 1 := by
    have h2p : r ^ 3 + 1 = 2 * ((r ^ 3 + 1) / 2) := by
      obtain ⟨t, rfl⟩ := hr_odd
      have : (2 * t + 1) ^ 3 + 1 = 2 * ((4 * t ^ 2 + 2 * t + 1) * (t + 1)) := by ring
      omega
    rw [h2p, mul_comm, pow_mul, hz]; norm_num
  have hrr : r ≤ r ^ 2 := by nlinarith
  have hexp2 : (r ^ 2 - r + 1) * ((r + 1) / 2) = (r ^ 3 + 1) / 2 := by
    obtain ⟨t, rfl⟩ := hr_odd
    have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h2 : ((2 * t + 1) ^ 3 + 1) / 2 = (4 * t ^ 2 + 2 * t + 1) * (t + 1) := by
      have : (2 * t + 1) ^ 3 + 1 = 2 * ((4 * t ^ 2 + 2 * t + 1) * (t + 1)) := by ring
      omega
    have h3 : (2 * t + 1) ^ 2 - (2 * t + 1) + 1 = 4 * t ^ 2 + 2 * t + 1 := by
      zify [(by nlinarith : 2 * t + 1 ≤ (2 * t + 1) ^ 2)]
      ring
    rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul]
    have hexp1 : (r ^ 2 - r + 1) * (r + 1) = r ^ 3 + 1 := by
      zify [hrr]; ring
    rw [hexp1, hM]
  · rw [← pow_mul, hexp2, hz]
  · have hmod' : (N : ℤ) ≡ ((r ^ 2 - r : ℕ) : ℤ) [ZMOD ((r ^ 3 + 1 : ℕ) : ℤ)] := by
      simpa [Nat.cast_sub hrr, Nat.cast_pow, Nat.cast_add] using hNmod
    have hpow : z ^ (N : ℤ) = z ^ ((r ^ 2 - r : ℕ) : ℤ) :=
      Mathlib2.x2612_10608_lem2_5_aux1 hz0 hM hmod'
    have hnat : z ^ N = z ^ (r ^ 2 - r) := by
      simpa only [zpow_natCast] using hpow
    unfold x2612_10608_P
    rw [zpow_sub₀ hz0, zpow_one, hpow, zpow_natCast, hnat]
    have hlam : z ^ (r ^ 2 - r + 1) = z ^ (r ^ 2 - r) * z := by rw [pow_succ]
    rw [hlam]
    have hzr : z ^ (r ^ 2 - r) ≠ 0 := pow_ne_zero _ hz0
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hz0, hzr, hzsub]
    ring
end

-- forge:entry x2612_10608_lem3_3 kind=proved origin=paper
section
/- Lemma 3.3 -/
theorem x2612_10608_lem3_3 {K : Type} [Field K] (hchar : ringChar K ≠ 2) (r N : ℕ) (hr : 3 ≤ r)
    (hr_odd : Odd r) (hN : 0 < N ∧ Even N)
    (hN1 : (N : ℤ) ≡ ((r : ℤ) ^ 2 + (r : ℤ)) [ZMOD ((r : ℤ) ^ 3 - 1)])
    (hN2 : (N : ℤ) ≡ ((r : ℤ) ^ 2 - (r : ℤ)) [ZMOD ((r : ℤ) ^ 3 + 1)])
    (z : K) (hz1 : z ≠ 1) (hz : z ^ ((r ^ 3 - 1) / 2) = -1 ∨ z ^ ((r ^ 3 + 1) / 2) = -1) :
    x2612_10608_P N z = 0 ↔ z = -1 := by
  have hr3 : 27 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
  have hz0 : z ≠ 0 := by
    intro h0; subst h0
    rcases hz with h | h
    · have hpos : (r ^ 3 - 1) / 2 ≠ 0 := by omega
      rw [zero_pow hpos] at h; exact zero_ne_one (by linear_combination -h)
    · have hpos : (r ^ 3 + 1) / 2 ≠ 0 := by omega
      rw [zero_pow hpos] at h; exact zero_ne_one (by linear_combination -h)
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  constructor
  · intro hP
    unfold x2612_10608_P at hP
    have hpow0 : z ^ (1 - (N : ℤ)) ≠ 0 := zpow_ne_zero _ hz0
    have hsq0 : ((z ^ N - 1) / (z - 1)) ^ 2 = 0 := (mul_eq_zero.mp hP).resolve_left hpow0
    have hdiv0 : (z ^ N - 1) / (z - 1) = 0 := eq_zero_of_pow_eq_zero hsq0
    have hzN : z ^ N = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hzsub)
    have hz2 : z ^ 2 = 1 := by
      rcases hz with hzm | hzp
      · have hM : z ^ (r ^ 3 - 1) = 1 := by
          have h2m : r ^ 3 - 1 = 2 * ((r ^ 3 - 1) / 2) := by
            obtain ⟨t, rfl⟩ := hr_odd
            have : (2 * t + 1) ^ 3 - 1 = 2 * ((4 * t ^ 2 + 6 * t + 3) * t) := by
              zify [Nat.one_le_pow 3 (2 * t + 1) (by omega)]; ring
            omega
          rw [h2m, mul_comm, pow_mul, hzm]; norm_num
        have h1 : 1 ≤ r ^ 3 := by omega
        have hmod' : (N : ℤ) ≡ ((r ^ 2 + r : ℕ) : ℤ) [ZMOD ((r ^ 3 - 1 : ℕ) : ℤ)] := by
          simpa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_add] using hN1
        have hpow : z ^ (N : ℤ) = z ^ ((r ^ 2 + r : ℕ) : ℤ) :=
          Mathlib2.x2612_10608_lem2_5_aux1 hz0 hM hmod'
        have hrr1 : z ^ (r ^ 2 + r) = 1 := by
          have hnat : z ^ N = z ^ (r ^ 2 + r) := by simpa only [zpow_natCast] using hpow
          rw [← hnat, hzN]
        have hrm1 : z ^ (r - 1) = 1 := by
          have heq : (r - 1) * (r ^ 2 + r) + (r - 1) = r ^ 3 - 1 := by
            zify [h1, (by omega : 1 ≤ r)]; ring
          have hmul : z ^ ((r - 1) * (r ^ 2 + r)) * z ^ (r - 1) = 1 := by
            rw [← pow_add, heq, hM]
          rw [mul_comm (r - 1), pow_mul, hrr1, one_pow, one_mul] at hmul
          exact hmul
        have heq2 : (r + 2) * (r - 1) + 2 = r ^ 2 + r := by
          zify [(by omega : 1 ≤ r)]; ring
        have hmul2 : z ^ ((r + 2) * (r - 1)) * z ^ 2 = 1 := by
          rw [← pow_add, heq2, hrr1]
        rw [mul_comm (r + 2), pow_mul, hrm1, one_pow, one_mul] at hmul2
        exact hmul2
      · have hM : z ^ (r ^ 3 + 1) = 1 := by
          have h2p : r ^ 3 + 1 = 2 * ((r ^ 3 + 1) / 2) := by
            obtain ⟨t, rfl⟩ := hr_odd
            have : (2 * t + 1) ^ 3 + 1 = 2 * ((4 * t ^ 2 + 2 * t + 1) * (t + 1)) := by ring
            omega
          rw [h2p, mul_comm, pow_mul, hzp]; norm_num
        have hrr : r ≤ r ^ 2 := by nlinarith
        have hmod' : (N : ℤ) ≡ ((r ^ 2 - r : ℕ) : ℤ) [ZMOD ((r ^ 3 + 1 : ℕ) : ℤ)] := by
          simpa [Nat.cast_sub hrr, Nat.cast_pow, Nat.cast_add] using hN2
        have hpow : z ^ (N : ℤ) = z ^ ((r ^ 2 - r : ℕ) : ℤ) :=
          Mathlib2.x2612_10608_lem2_5_aux1 hz0 hM hmod'
        have hrr1 : z ^ (r ^ 2 - r) = 1 := by
          have hnat : z ^ N = z ^ (r ^ 2 - r) := by simpa only [zpow_natCast] using hpow
          rw [← hnat, hzN]
        have hrp1 : z ^ (r + 1) = 1 := by
          have heq : (r + 1) * (r ^ 2 - r) + (r + 1) = r ^ 3 + 1 := by
            zify [hrr]; ring
          have hmul : z ^ ((r + 1) * (r ^ 2 - r)) * z ^ (r + 1) = 1 := by
            rw [← pow_add, heq, hM]
          rw [mul_comm (r + 1), pow_mul, hrr1, one_pow, one_mul] at hmul
          exact hmul
        have heq2 : (r - 2) * (r + 1) + 2 = r ^ 2 - r := by
          zify [hrr, (by omega : 2 ≤ r)]; ring
        have hmul2 : z ^ ((r - 2) * (r + 1)) * z ^ 2 = 1 := by
          rw [← pow_add, heq2, hrr1]
        rw [mul_comm (r - 2), pow_mul, hrp1, one_pow, one_mul] at hmul2
        exact hmul2
    rcases sq_eq_one_iff.mp hz2 with h1 | hm1
    · exact absurd h1 hz1
    · exact hm1
  · intro hm1; subst hm1
    unfold x2612_10608_P
    obtain ⟨m, hm⟩ := hN.2
    have hpow : (-1 : K) ^ N = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
    rw [hpow, sub_self, zero_div, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
end

-- forge:entry x2612_10608_lemA_1 kind=proved origin=paper
section
/- Lemma A.1 -/
theorem x2612_10608_lemA_1 {K : Type} [Field K] (lam d X Y : K) (hX0 : X ≠ 0) (hY0 : Y ≠ 0)
    (h1 : (1 - d) * X + (lam * d - 1) ≠ 0) (h2 : (1 - d) * Y + (lam * d - 1) ≠ 0)
    (h3 : (1 - d) * lam + (lam * d - 1) * X * Y ≠ 0) :
    x2612_10608_T lam d X * x2612_10608_T lam d Y * x2612_10608_T lam d (lam / (X * Y)) - lam * d ^ 2 =
      -(d ^ 2 * lam * (d - 1) * (d * lam - 1) * (d ^ 2 * lam - 1) * (X - 1) * (Y - 1) * (X * Y - lam)) /
        (((1 - d) * X + (lam * d - 1)) * ((1 - d) * Y + (lam * d - 1)) * ((1 - d) * lam + (lam * d - 1) * X * Y)) := by
  unfold x2612_10608_T
  set D1 := (1 - d) * X + (lam * d - 1)
  set D2 := (1 - d) * Y + (lam * d - 1)
  set D3 := (1 - d) * lam + (lam * d - 1) * X * Y
  have h1' : (1 - d) * X + lam * d - 1 = D1 := by simp only [D1]; ring
  have h2' : (1 - d) * Y + lam * d - 1 = D2 := by simp only [D2]; ring
  have h3_eq : (d * (lam * d - 1) * (lam / (X * Y)) + lam * d * (1 - d)) /
      ((1 - d) * (lam / (X * Y)) + lam * d - 1) =
      (d * lam * (lam * d - 1) + lam * d * (1 - d) * X * Y) / D3 := by
    have hXY : X * Y ≠ 0 := mul_ne_zero hX0 hY0
    have hnum : d * (lam * d - 1) * (lam / (X * Y)) + lam * d * (1 - d) =
        (d * lam * (lam * d - 1) + lam * d * (1 - d) * X * Y) / (X * Y) := by
      field_simp [hXY]
    have hden : (1 - d) * (lam / (X * Y)) + lam * d - 1 = D3 / (X * Y) := by
      simp only [D3]; field_simp [hXY]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hXY]
  rw [h1', h2', h3_eq]
  have hD : D1 * D2 * D3 ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  rw [div_mul_div_comm, div_mul_div_comm, div_sub' hD]
  congr 1
  simp only [D1, D2, D3]
  ring
end

-- forge:entry x2612_10608_lem2_2 kind=proved origin=paper
section
/- Lemma 2.2 -/
lemma x2612_10608_lem2_2_aux1 {K : Type} [Field K] (a u : K) (hu : u ≠ 0) :
    ∀ k : ℕ, (x2612_10608_dickson2 k a).eval (u + a / u) * (u - a / u) =
      u ^ (k + 1) - (a / u) ^ (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      unfold x2612_10608_dickson2
      simp [Finset.sum_range_succ]
    | 1 =>
      unfold x2612_10608_dickson2
      simp [Finset.sum_range_succ]
      ring
    | n + 2 =>
      have hrec : (x2612_10608_dickson2 (n + 2) a).eval (u + a / u) =
          (u + a / u) * (x2612_10608_dickson2 (n + 1) a).eval (u + a / u) -
            a * (x2612_10608_dickson2 n a).eval (u + a / u) := by
        unfold x2612_10608_dickson2
        simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        set x := u + a / u
        have hstep : ∀ i : ℕ, i ≤ (n + 2) / 2 →
            (Nat.choose (n + 2 - i) i : K) * (-a) ^ i * x ^ (n + 2 - 2 * i) =
              (if i ≤ (n + 1) / 2 then (Nat.choose (n + 1 - i) i : K) * (-a) ^ i * x ^ (n + 1 - 2 * i) * x else 0) +
              (if 1 ≤ i then (Nat.choose (n + 1 - i) (i - 1) : K) * (-a) ^ i * x ^ (n + 2 - 2 * i) else 0) := by
          intro i hi
          cases i with
          | zero =>
            simp only [Nat.zero_le, ↓reduceIte, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
              pow_zero, one_mul, mul_one, show ¬ (1 : ℕ) ≤ 0 by omega, add_zero]
            rw [pow_succ]
          | succ j =>
            have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
            have hchoose : Nat.choose (n + 2 - (j + 1)) (j + 1) =
                Nat.choose (n + 1 - (j + 1)) (j + 1) + Nat.choose (n + 1 - (j + 1)) j := by
              have hsub : n + 2 - (j + 1) = (n + 1 - (j + 1)) + 1 := by omega
              rw [hsub, Nat.choose_succ_succ, add_comm]
            by_cases hjm : j + 1 ≤ (n + 1) / 2
            · simp only [hjm, ↓reduceIte, hj1, Nat.add_sub_cancel]
              have hpow : x ^ (n + 2 - 2 * (j + 1)) = x ^ (n + 1 - 2 * (j + 1)) * x := by
                have hexp : n + 2 - 2 * (j + 1) = (n + 1 - 2 * (j + 1)) + 1 := by omega
                rw [hexp, pow_succ]
              rw [hchoose, Nat.cast_add, hpow]
              ring
            · simp only [hjm, ↓reduceIte, hj1, Nat.add_sub_cancel, zero_add]
              have hzero : Nat.choose (n + 1 - (j + 1)) (j + 1) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              rw [hchoose, hzero, zero_add]
        rw [Finset.sum_congr rfl (fun i hi => hstep i (by exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
        rw [Finset.sum_add_distrib]
        have hsum1 :
            (Finset.range ((n + 2) / 2 + 1)).sum
              (fun i => if i ≤ (n + 1) / 2 then (Nat.choose (n + 1 - i) i : K) * (-a) ^ i * x ^ (n + 1 - 2 * i) * x else 0) =
            x * (Finset.range ((n + 1) / 2 + 1)).sum
              (fun i => (Nat.choose (n + 1 - i) i : K) * (-a) ^ i * x ^ (n + 1 - 2 * i)) := by
          rw [Finset.mul_sum]
          have hsub : Finset.range ((n + 1) / 2 + 1) ⊆ Finset.range ((n + 2) / 2 + 1) := by
            intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro i hi
            have hi' : i ≤ (n + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hi', ↓reduceIte]; ring
          · intro i hi hni
            have : ¬ i ≤ (n + 1) / 2 := by
              simp only [Finset.mem_range] at hi hni; omega
            simp only [this, ↓reduceIte]
        have hsum2 :
            (Finset.range ((n + 2) / 2 + 1)).sum
              (fun i => if 1 ≤ i then (Nat.choose (n + 1 - i) (i - 1) : K) * (-a) ^ i * x ^ (n + 2 - 2 * i) else 0) =
            -(a * (Finset.range (n / 2 + 1)).sum
              (fun j => (Nat.choose (n - j) j : K) * (-a) ^ j * x ^ (n - 2 * j))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          have hrange : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
          rw [hrange, Finset.sum_range_succ']
          rw [if_neg (by omega), add_zero]
          apply Finset.sum_congr rfl
          intro j _
          have h1 : 1 ≤ j + 1 := Nat.succ_pos j
          simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
          have hsub1 : n + 1 - (j + 1) = n - j := by omega
          have hsub2 : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
          rw [hsub1, hsub2, pow_succ]
          ring
        rw [hsum1, hsum2]
        ring
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      rw [hrec]
      have hkey : ((u + a / u) * (x2612_10608_dickson2 (n + 1) a).eval (u + a / u) -
          a * (x2612_10608_dickson2 n a).eval (u + a / u)) * (u - a / u) =
          (u + a / u) * ((x2612_10608_dickson2 (n + 1) a).eval (u + a / u) * (u - a / u)) -
          a * ((x2612_10608_dickson2 n a).eval (u + a / u) * (u - a / u)) := by ring
      rw [hkey, ih1, ih0]
      set v := a / u
      have huv : u * v = a := mul_div_cancel₀ a hu
      rw [← huv]
      ring

theorem x2612_10608_lem2_2 {K : Type} [Field K] (N : ℕ) (hN : 0 < N ∧ Even N) (a u : K)
    (ha : a ≠ 0) (hu : u ≠ 0) (hz1 : u ^ 2 / a ≠ 1) :
    ((x2612_10608_dickson2 (N - 1) a).eval (u + a / u)) ^ 2 = a ^ (N - 1) * x2612_10608_P N (u ^ 2 / a) ∧
      x2612_10608_P N (u ^ 2 / a)⁻¹ = x2612_10608_P N (u ^ 2 / a) := by
  have hz0 : u ^ 2 / a ≠ 0 := div_ne_zero (pow_ne_zero 2 hu) ha
  have hdiff : u - a / u ≠ 0 := by
    intro h0
    apply hz1
    have h1 : u = a / u := sub_eq_zero.mp h0
    have h2 : u ^ 2 = a := by
      have := congrArg (u * ·) h1
      rw [mul_div_cancel₀ a hu] at this
      linear_combination this
    rw [h2, div_self ha]
  constructor
  · have hid := x2612_10608_lem2_2_aux1 a u hu (N - 1)
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN.1
    rw [hN1] at hid
    have hE : (x2612_10608_dickson2 (N - 1) a).eval (u + a / u) = (u ^ N - (a / u) ^ N) / (u - a / u) :=
      eq_div_of_mul_eq hdiff hid
    rw [hE]
    unfold x2612_10608_P
    rw [zpow_sub₀ hz0, zpow_one, zpow_natCast]
    have hsub : u ^ 2 / a - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have haN : a ^ (N - 1) * a = a ^ N := by rw [← pow_succ, hN1]
    have hpow2 : (u ^ 2 / a) ^ N = (u ^ N) ^ 2 / a ^ N := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul]
    rw [hpow2, show (a / u) ^ N = a ^ N / u ^ N from div_pow a u N]
    have huN : u ^ N ≠ 0 := pow_ne_zero N hu
    have haN0 : a ^ N ≠ 0 := pow_ne_zero N ha
    have h1 : (u ^ N - a ^ N / u ^ N) / (u - a / u) = ((u ^ N) ^ 2 - a ^ N) / (u ^ (N - 1) * (u ^ 2 - a)) := by
      have hu2a : u ^ 2 - a ≠ 0 := by
        intro h0; apply hz1; have : u ^ 2 = a := sub_eq_zero.mp h0; rw [this, div_self ha]
      have huNm1 : u ^ (N - 1) ≠ 0 := pow_ne_zero _ hu
      have huN_eq : u ^ (N - 1) * u = u ^ N := by rw [← pow_succ, hN1]
      rw [div_eq_div_iff hdiff (mul_ne_zero huNm1 hu2a)]
      have hlhs : (u ^ N - a ^ N / u ^ N) * (u ^ (N - 1) * (u ^ 2 - a)) =
          ((u ^ N) ^ 2 - a ^ N) * (u ^ (N - 1) * (u ^ 2 - a)) / u ^ N := by
        field_simp [huN]
      rw [hlhs, div_eq_iff huN]
      have hmid : (u - a / u) * u = u ^ 2 - a := by field_simp [hu]
      calc ((u ^ N) ^ 2 - a ^ N) * (u ^ (N - 1) * (u ^ 2 - a))
          = ((u ^ N) ^ 2 - a ^ N) * (u ^ (N - 1) * ((u - a / u) * u)) := by rw [hmid]
        _ = ((u ^ N) ^ 2 - a ^ N) * (u - a / u) * (u ^ (N - 1) * u) := by ring
        _ = ((u ^ N) ^ 2 - a ^ N) * (u - a / u) * u ^ N := by rw [huN_eq]
    have h2 : ((u ^ N) ^ 2 / a ^ N - 1) / (u ^ 2 / a - 1) = a * ((u ^ N) ^ 2 - a ^ N) / (a ^ N * (u ^ 2 - a)) := by
      have hu2a : u ^ 2 - a ≠ 0 := by
        intro h0; apply hz1; have : u ^ 2 = a := sub_eq_zero.mp h0; rw [this, div_self ha]
      rw [div_eq_div_iff hsub (mul_ne_zero haN0 hu2a)]
      have hlhs : ((u ^ N) ^ 2 / a ^ N - 1) * (a ^ N * (u ^ 2 - a)) = ((u ^ N) ^ 2 - a ^ N) * (u ^ 2 - a) := by
        field_simp [haN0]
      have hrhs : a * ((u ^ N) ^ 2 - a ^ N) * (u ^ 2 / a - 1) = ((u ^ N) ^ 2 - a ^ N) * (u ^ 2 - a) := by
        field_simp [ha]
      rw [hlhs, hrhs]
    rw [h1, h2]
    have hu2a : u ^ 2 - a ≠ 0 := by
      intro h0; apply hz1; have : u ^ 2 = a := sub_eq_zero.mp h0; rw [this, div_self ha]
    have huNm1 : u ^ (N - 1) ≠ 0 := pow_ne_zero _ hu
    have huN_eq : u ^ (N - 1) * u = u ^ N := by rw [← pow_succ, hN1]
    have huNm1_sq : (u ^ (N - 1)) ^ 2 * u ^ 2 = (u ^ N) ^ 2 := by
      rw [← mul_pow, huN_eq]
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]
    have hd1 : (u ^ (N - 1)) ^ 2 * (u ^ 2 - a) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 huNm1) (pow_ne_zero 2 hu2a)
    have hd2 : (a ^ N) ^ 2 * (u ^ 2 - a) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 haN0) (pow_ne_zero 2 hu2a)
    have hfac : u ^ 2 / a / ((u ^ N) ^ 2 / a ^ N) = u ^ 2 * a ^ N / (a * (u ^ N) ^ 2) := by
      field_simp [ha, haN0, huN]
    rw [hfac]
    have hd3 : a * (u ^ N) ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 huN)
    rw [div_mul_div_comm, ← mul_div_assoc, div_eq_div_iff hd1 (mul_ne_zero hd3 hd2)]
    calc ((u ^ N) ^ 2 - a ^ N) ^ 2 * (a * (u ^ N) ^ 2 * ((a ^ N) ^ 2 * (u ^ 2 - a) ^ 2))
        = ((u ^ N) ^ 2 - a ^ N) ^ 2 * a * (a ^ N) ^ 2 * (u ^ 2 - a) ^ 2 * (u ^ N) ^ 2 := by ring
      _ = ((u ^ N) ^ 2 - a ^ N) ^ 2 * a * (a ^ N) ^ 2 * (u ^ 2 - a) ^ 2 * ((u ^ (N - 1)) ^ 2 * u ^ 2) := by rw [huNm1_sq]
      _ = a ^ N * u ^ 2 * a ^ N * a * ((u ^ N) ^ 2 - a ^ N) ^ 2 * ((u ^ (N - 1)) ^ 2 * (u ^ 2 - a) ^ 2) := by ring
      _ = (a ^ (N - 1) * a) * u ^ 2 * a ^ N * a * ((u ^ N) ^ 2 - a ^ N) ^ 2 * ((u ^ (N - 1)) ^ 2 * (u ^ 2 - a) ^ 2) := by rw [haN]
      _ = a ^ (N - 1) * (u ^ 2 * a ^ N * (a ^ 2 * ((u ^ N) ^ 2 - a ^ N) ^ 2)) * ((u ^ (N - 1)) ^ 2 * (u ^ 2 - a) ^ 2) := by ring
  · unfold x2612_10608_P
    set z := u ^ 2 / a
    have hinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hinv1 : z⁻¹ - 1 ≠ 0 := by
      intro h0
      apply hz1
      have : z⁻¹ = 1 := sub_eq_zero.mp h0
      simpa using congrArg Inv.inv this
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zpow_sub₀ hinv0, zpow_one, zpow_natCast, zpow_sub₀ hz0, zpow_one, zpow_natCast, inv_pow]
    have hzN : z ^ N ≠ 0 := pow_ne_zero N hz0
    have h1 : (z ^ N)⁻¹ - 1 = -(z ^ N - 1) / z ^ N := by field_simp [hzN]; ring
    have h2 : z⁻¹ - 1 = -(z - 1) / z := by field_simp [hz0]; ring
    rw [h1, h2, div_div_div_eq, div_inv_eq_mul]
    field_simp [hz0, hzsub, hzN]
end

-- forge:entry x2612_10608_lem4_3 kind=proved origin=paper
section
/- Lemma 4.3 -/
lemma x2612_10608_lem4_3_aux1 {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (e : ℕ) :
    ∀ x y : F, (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  induction e with
  | zero => intro x y; simp
  | succ e ih =>
    intro x y
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

lemma x2612_10608_lem4_3_aux2 {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (e : ℕ) (hp : p ≠ 2) :
    ∀ x y : F, (x - y) ^ (p ^ e) = x ^ (p ^ e) - y ^ (p ^ e) := by
  intro x y
  have hodd : Odd (p ^ e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  rw [sub_eq_add_neg, x2612_10608_lem4_3_aux1 e, Odd.neg_pow hodd, ← sub_eq_add_neg]

theorem x2612_10608_lem4_3 (p e N : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (he : 1 ≤ e)
    {F : Type} [Field F] [Fintype F] (hcard : Fintype.card F = (p ^ e) ^ 3)
    (hN : 0 < N ∧ Even N)
    (hNmod : (N : ℤ) ≡ ((p ^ e : ℤ) ^ 2 + (p ^ e : ℤ)) [ZMOD (((p ^ e : ℤ) ^ 3) - 1)])
    (z w : F) (hz : z ^ (((p ^ e) ^ 3 - 1) / 2) = -1) (hw : w ^ (((p ^ e) ^ 3 - 1) / 2) = -1)
    (hP : x2612_10608_P N z = x2612_10608_P N w) : w = z ∨ w = z⁻¹ := by
  haveI : Fact p.Prime := ⟨hp⟩
  set r := p ^ e
  have hr_ge : 3 ≤ r := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hr_odd : Odd r := (hp.odd_of_ne_two hp_odd).pow
  have hcard_pow : Fintype.card F = p ^ (3 * e) := by
    rw [hcard, ← pow_mul, mul_comm]
  haveI : CharP F p := by
    haveI hcp : CharP F (ringChar F) := ringChar.charP F
    have hq_prime : Nat.Prime (ringChar F) := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp' | h0
      · exact hp'
      · exfalso
        haveI : CharP F 0 := by rwa [h0] at hcp
        haveI : CharZero F := CharP.charP_to_charZero F
        exact not_finite F
    obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
    have hdvd : ringChar F ∣ Fintype.card F := by
      rw [hn]
      exact dvd_pow_self _ (PNat.ne_zero n)
    rw [hcard_pow] at hdvd
    have hqp : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd)
    rwa [← hqp]
  have hneg1_ne_one : (-1 : F) ≠ 1 := by
    intro h
    have h2 : (2 : F) = 0 := by linear_combination -h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hp_odd h2'
  have hz1 : z ≠ 1 := by intro h; subst h; rw [one_pow] at hz; exact hneg1_ne_one hz.symm
  have hw1 : w ≠ 1 := by intro h; subst h; rw [one_pow] at hw; exact hneg1_ne_one hw.symm
  have hr3 : 27 ≤ r ^ 3 := Nat.pow_le_pow_left hr_ge 3
  have hpos_half : (r ^ 3 - 1) / 2 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by
    intro h; subst h; rw [zero_pow hpos_half] at hz
    exact zero_ne_one (by linear_combination -hz)
  have hw0 : w ≠ 0 := by
    intro h; subst h; rw [zero_pow hpos_half] at hw
    exact zero_ne_one (by linear_combination -hw)
  obtain ⟨hlam_ns, hPz⟩ := Mathlib2.x2612_10608_lem3_1 r N hr_ge hr_odd hN hNmod z hz1 hz
  obtain ⟨hmu_ns, hPw⟩ := Mathlib2.x2612_10608_lem3_1 r N hr_ge hr_odd hN hNmod w hw1 hw
  set lam := z ^ (r ^ 2 + r + 1)
  set mu := w ^ (r ^ 2 + r + 1)
  have hlam0 : lam ≠ 0 := pow_ne_zero _ hz0
  have hmu0 : mu ≠ 0 := pow_ne_zero _ hw0
  have hlam1 : lam ≠ 1 := by intro h; rw [h, one_pow] at hlam_ns; exact hneg1_ne_one hlam_ns.symm
  have hmu1 : mu ≠ 1 := by intro h; rw [h, one_pow] at hmu_ns; exact hneg1_ne_one hmu_ns.symm
  have heq : (z - lam) ^ 2 / (lam * (z - 1) ^ 2) = (w - mu) ^ 2 / (mu * (w - 1) ^ 2) := by
    rw [← hPz, ← hPw, hP]
  -- Existence of d ∈ F with d^2 = mu / lam and d^r = d via IsCyclic Fˣ
  classical
  have hratio_pow : (mu / lam) ^ ((r - 1) / 2) = 1 := by
    rw [div_pow, hmu_ns, hlam_ns, div_self (neg_ne_zero.mpr one_ne_zero)]
  have hcard_units : Fintype.card Fˣ = r ^ 3 - 1 := by
    rw [Fintype.card_units, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let u_ratio : Fˣ := Units.mk0 (mu / lam) (div_ne_zero hmu0 hlam0)
  obtain ⟨k, hk⟩ := hg u_ratio
  dsimp only at hk
  have hord_g : orderOf g = r ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  have hgk_pow : g ^ (k * (((r - 1) / 2 : ℕ) : ℤ)) = 1 := by
    rw [zpow_mul, hk]
    ext
    simp only [Units.val_zpow_eq_zpow_val, Units.val_one, zpow_natCast, u_ratio, Units.val_mk0]
    exact hratio_pow
  have hdvd1 : (r ^ 3 - 1 : ℤ) ∣ k * (((r - 1) / 2 : ℕ) : ℤ) := by
    have h1 : (1 : ℕ) ≤ r ^ 3 := by omega
    have hord_z : ((orderOf g : ℕ) : ℤ) = (r ^ 3 - 1 : ℤ) := by
      rw [hord_g, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    rw [← hord_z]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hgk_pow
  have hr3_fac : (r ^ 3 - 1 : ℤ) = 2 * ((r ^ 2 + r + 1 : ℤ) * (((r - 1) / 2 : ℕ) : ℤ)) := by
    obtain ⟨t, ht⟩ := hr_odd
    have h1 : (r - 1) / 2 = t := by omega
    rw [h1, ht]
    push_cast
    ring
  have hpos_r2 : (0 : ℤ) < (((r - 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 0 < (r - 1) / 2)
  have hdvd2 : (2 * (r ^ 2 + r + 1 : ℤ)) ∣ k := by
    rw [hr3_fac] at hdvd1
    obtain ⟨c, hc⟩ := hdvd1
    refine ⟨c, ?_⟩
    nlinarith
  obtain ⟨m, hm⟩ := hdvd2
  let d_u : Fˣ := g ^ ((r ^ 2 + r + 1 : ℤ) * m)
  set d : F := (d_u : F)
  have hd_sq : d ^ 2 = mu / lam := by
    have h1 : d_u ^ (2 : ℤ) = u_ratio := by
      rw [← hk, hm]
      simp only [d_u, ← zpow_mul]
      congr 1; ring
    have := congrArg Units.val h1
    simpa [d, u_ratio] using this
  have hd_r : d ^ r = d := by
    have hd_rm1 : d_u ^ ((r - 1 : ℕ) : ℤ) = 1 := by
      simp only [d_u, ← zpow_mul]
      rw [← orderOf_dvd_iff_zpow_eq_one, hord_g]
      have h1 : 1 ≤ r ^ 3 := by omega
      have h2 : 1 ≤ r := by omega
      have hfac : ((r ^ 3 - 1 : ℕ) : ℤ) = (r ^ 2 + r + 1 : ℤ) * ((r - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_one]; ring
      rw [hfac]
      refine ⟨m, ?_⟩; ring
    have h1 : d ^ (r - 1) = 1 := by
      have := congrArg Units.val hd_rm1
      simpa [d] using this
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1, pow_succ, h1, one_mul]
  obtain ⟨d', hd'_cases, _, hden_z, hw_eq⟩ :=
    Mathlib2.x2612_10608_lem4_2 z w lam mu d hz1 hw1 hlam0 hlam1 hmu0 hmu1 heq hd_sq
  have hd'_sq : d' ^ 2 = mu / lam := by
    rcases hd'_cases with rfl | rfl
    · exact hd_sq
    · simpa using hd_sq
  have hd'_r : d' ^ r = d' := by
    rcases hd'_cases with rfl | rfl
    · exact hd_r
    · rw [Odd.neg_pow hr_odd, hd_r]
  have hlam_r : lam ^ r = lam := by
    have h1 : lam ^ (r - 1) = 1 := by
      have h2m : r - 1 = 2 * ((r - 1) / 2) := by obtain ⟨t, ht⟩ := hr_odd; omega
      rw [h2m, mul_comm, pow_mul, hlam_ns]; norm_num
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1, pow_succ, h1, one_mul]
  -- Frobenius compatibility of T_{lam, d'}
  have hT_frob : ∀ x : F, (x2612_10608_T lam d' x) ^ r = x2612_10608_T lam d' (x ^ r) := by
    intro x
    unfold x2612_10608_T
    rw [div_pow,
      x2612_10608_lem4_3_aux1 e, x2612_10608_lem4_3_aux2 e hp_odd,
      x2612_10608_lem4_3_aux1 e,
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      x2612_10608_lem4_3_aux2 e hp_odd, x2612_10608_lem4_3_aux2 e hp_odd,
      mul_pow, one_pow, hd'_r, hlam_r]
  have hwr : w ^ r = x2612_10608_T lam d' (z ^ r) := by
    rw [hw_eq, hT_frob]
  have hwr2 : w ^ (r ^ 2) = x2612_10608_T lam d' (z ^ (r ^ 2)) := by
    rw [sq, pow_mul, hwr, hT_frob, ← pow_mul, ← sq]
  have hz_prod : z * z ^ r * z ^ (r ^ 2) = lam := by
    simp only [lam, ← pow_add]
    congr 1; ring
  have hw_prod : w * w ^ r * w ^ (r ^ 2) = lam * d' ^ 2 := by
    have h1 : w * w ^ r * w ^ (r ^ 2) = mu := by
      simp only [mu, ← pow_add]
      congr 1; ring
    rw [h1, hd'_sq]; field_simp [hlam0]
  have hzr2 : z ^ (r ^ 2) = lam / (z * z ^ r) := by
    have hzzr0 : z * z ^ r ≠ 0 := mul_ne_zero hz0 (pow_ne_zero r hz0)
    exact eq_div_of_mul_eq hzzr0 (by linear_combination hz_prod)
  have hden_z' : (1 - d') * z + (lam * d' - 1) ≠ 0 := by rwa [← add_sub_assoc]
  have hden_zr : (1 - d') * z ^ r + (lam * d' - 1) ≠ 0 := by
    have hpow : ((1 - d') * z + (lam * d' - 1)) ^ r = (1 - d') * z ^ r + (lam * d' - 1) := by
      rw [x2612_10608_lem4_3_aux1 e, mul_pow, x2612_10608_lem4_3_aux2 e hp_odd,
        x2612_10608_lem4_3_aux2 e hp_odd, mul_pow, one_pow, hd'_r, hlam_r]
    rw [← hpow]
    exact pow_ne_zero r hden_z'
  have hden_zr2 : (1 - d') * lam + (lam * d' - 1) * z * z ^ r ≠ 0 := by
    have hpow : ((1 - d') * z ^ r + (lam * d' - 1)) ^ r = (1 - d') * z ^ (r ^ 2) + (lam * d' - 1) := by
      rw [x2612_10608_lem4_3_aux1 e, mul_pow, x2612_10608_lem4_3_aux2 e hp_odd,
        x2612_10608_lem4_3_aux2 e hp_odd, mul_pow, one_pow, hd'_r, hlam_r, ← pow_mul, ← sq]
    have hne : (1 - d') * z ^ (r ^ 2) + (lam * d' - 1) ≠ 0 := by
      rw [← hpow]; exact pow_ne_zero r hden_zr
    rw [hzr2] at hne
    intro h0
    apply hne
    have hzzr0 : z * z ^ r ≠ 0 := mul_ne_zero hz0 (pow_ne_zero r hz0)
    field_simp [hzzr0]
    linear_combination h0
  have hA1 := Mathlib2.x2612_10608_lemA_1 lam d' z (z ^ r) hz0 (pow_ne_zero r hz0) hden_z' hden_zr hden_zr2
  have hlhs0 : x2612_10608_T lam d' z * x2612_10608_T lam d' (z ^ r) *
      x2612_10608_T lam d' (lam / (z * z ^ r)) - lam * d' ^ 2 = 0 := by
    rw [← hzr2, ← hw_eq, ← hwr, ← hwr2, hw_prod, sub_self]
  rw [hlhs0] at hA1
  have hden_all : ((1 - d') * z + (lam * d' - 1)) * ((1 - d') * z ^ r + (lam * d' - 1)) *
      ((1 - d') * lam + (lam * d' - 1) * z * z ^ r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden_z' hden_zr) hden_zr2
  have hnum0 : d' ^ 2 * lam * (d' - 1) * (d' * lam - 1) * (d' ^ 2 * lam - 1) *
      (z - 1) * (z ^ r - 1) * (z * z ^ r - lam) = 0 := by
    have := (div_eq_zero_iff.mp hA1.symm).resolve_right hden_all
    linear_combination -this
  have hd'0 : d' ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hd'_sq
    exact div_ne_zero hmu0 hlam0 hd'_sq.symm
  have hd2lam : d' ^ 2 * lam - 1 ≠ 0 := by
    intro h0
    apply hmu1
    have : d' ^ 2 * lam = 1 := sub_eq_zero.mp h0
    rw [hd'_sq] at this
    field_simp [hlam0] at this
    exact this
  have hzr_ne1 : z ^ r - 1 ≠ 0 := by
    intro h0
    apply hz1
    have h1 : (z - 1) ^ r = 0 := by
      rw [x2612_10608_lem4_3_aux2 e hp_odd, one_pow, h0]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have hzzr_ne : z * z ^ r - lam ≠ 0 := by
    intro h0
    apply hz1
    have h1 : z * z ^ r = lam := sub_eq_zero.mp h0
    rw [h1] at hz_prod
    have hzr2_1 : z ^ (r ^ 2) = 1 := by
      have := mul_left_cancel₀ hlam0 (by simpa [mul_one] using hz_prod : lam * z ^ (r ^ 2) = lam * 1)
      exact this
    have h2 : (z - 1) ^ (r ^ 2) = 0 := by
      rw [sq, pow_mul, x2612_10608_lem4_3_aux2 e hp_odd, one_pow,
        x2612_10608_lem4_3_aux2 e hp_odd, one_pow, ← pow_mul, ← sq, hzr2_1, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
  have hfac : (d' - 1) * (d' * lam - 1) = 0 := by
    have hrest : d' ^ 2 * lam * (d' ^ 2 * lam - 1) * (z - 1) * (z ^ r - 1) * (z * z ^ r - lam) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd'0) hlam0) hd2lam)
        (sub_ne_zero.mpr hz1)) hzr_ne1) hzzr_ne
    have hprod : ((d' - 1) * (d' * lam - 1)) *
        (d' ^ 2 * lam * (d' ^ 2 * lam - 1) * (z - 1) * (z ^ r - 1) * (z * z ^ r - lam)) = 0 := by
      linear_combination hnum0
    exact (mul_eq_zero.mp hprod).resolve_right hrest
  rcases mul_eq_zero.mp hfac with hd1 | hdlam1
  · left
    have hd_eq : d' = 1 := sub_eq_zero.mp hd1
    rw [hw_eq, hd_eq]
    unfold x2612_10608_T
    have hlam1' : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    field_simp [hlam1']
    ring
  · right
    have hd_eq : d' * lam = 1 := sub_eq_zero.mp hdlam1
    rw [hw_eq]
    unfold x2612_10608_T
    have h1d : 1 - d' ≠ 0 := by
      intro h0
      have : d' = 1 := by linear_combination -h0
      rw [this, one_mul] at hd_eq
      exact hlam1 hd_eq
    have hden' : (1 - d') * z + lam * d' - 1 = (1 - d') * z := by linear_combination hd_eq
    have hlamd : lam * d' = 1 := by linear_combination hd_eq
    rw [hden', hlamd]
    field_simp [h1d, hz0]
    ring
end

-- forge:entry x2612_11282_hsum kind=definition origin=definition
section
/- h-fold sumset hA = {a_1 + ... + a_h : a_i in A} -/
def x2612_11282_hsum (h : ℕ) (A : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ f : Fin h → ℕ, (∀ i, f i ∈ A) ∧ (Finset.univ.sum f) = n}
end

-- forge:entry x2612_11282_sigma kind=definition origin=definition
section
/- At-most-h sumset Sigma_{<=h}(A) = union_{i=1}^h iA -/
def x2612_11282_sigma (h : ℕ) (A : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ h ∧ n ∈ x2612_11282_hsum i A}
end

-- forge:entry x2612_11282_NS kind=definition origin=definition
section
/- Neighborhood N_S(a) of a in nontrivial additive quadruples x1+x2=x3+x4 in S -/
def x2612_11282_NS (S : Set ℕ) (a : ℕ) : Set ℕ :=
  {x ∈ S | x = a ∨ ∃ b c d : ℕ, b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
    ((a + x = c + d ∧ a ≠ c ∧ a ≠ d) ∨ (a + b = x + d ∧ a ≠ x ∧ a ≠ d))}
end

-- forge:entry x2612_11282_lem2_2_props kind=proved origin=paper
section
/- Lemma 2.2 (i) & (ii) -/
theorem x2612_11282_lem2_2_props (S : Set ℕ) (D : Finset ℕ) (hD : (D : Set ℕ) ⊆ S) (hDcard : D.card = 3)
    (hsep : ∀ a ∈ D, ∀ a' ∈ D, a ≠ a' → Disjoint (x2612_11282_NS S a) (x2612_11282_NS S a')) :
    (∀ x ∈ S, ∀ a₁ ∈ D, ∀ a₂ ∈ D,
      (∃ b₁ c₁ : ℕ, b₁ ∈ S ∧ c₁ ∈ S ∧ a₁ + x = b₁ + c₁ ∧ a₁ ≠ b₁ ∧ a₁ ≠ c₁) →
      (∃ b₂ c₂ : ℕ, b₂ ∈ S ∧ c₂ ∈ S ∧ a₂ + x = b₂ + c₂ ∧ a₂ ≠ b₂ ∧ a₂ ≠ c₂) → a₁ = a₂) ∧
    (∀ t : ℤ, ¬ ∃ a₁ ∈ D, ∃ a₂ ∈ D, ∃ a₃ ∈ D, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      (∃ x₁ ∈ S, (x₁ : ℤ) = t - a₁) ∧ (∃ x₂ ∈ S, (x₂ : ℤ) = t - a₂) ∧ (∃ x₃ ∈ S, (x₃ : ℤ) = t - a₃)) := by
  constructor
  · intro x hx a₁ ha₁ a₂ ha₂ ⟨b₁, c₁, hb₁, hc₁, heq₁, hnb₁, hnc₁⟩ ⟨b₂, c₂, hb₂, hc₂, heq₂, hnb₂, hnc₂⟩
    by_contra hne
    have hx₁ : x ∈ x2612_11282_NS S a₁ := ⟨hx, Or.inr ⟨b₁, b₁, c₁, hb₁, hb₁, hc₁, Or.inl ⟨heq₁, hnb₁, hnc₁⟩⟩⟩
    have hx₂ : x ∈ x2612_11282_NS S a₂ := ⟨hx, Or.inr ⟨b₂, b₂, c₂, hb₂, hb₂, hc₂, Or.inl ⟨heq₂, hnb₂, hnc₂⟩⟩⟩
    exact Set.disjoint_left.mp (hsep a₁ ha₁ a₂ ha₂ hne) hx₁ hx₂
  · rintro t ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23, ⟨x₁, hx₁, he₁⟩, ⟨x₂, hx₂, he₂⟩, ⟨x₃, hx₃, he₃⟩⟩
    have hs12 : a₁ + x₁ = a₂ + x₂ := by omega
    have hs13 : a₁ + x₁ = a₃ + x₃ := by omega
    have hs23 : a₂ + x₂ = a₃ + x₃ := by omega
    by_cases h1x2 : a₁ = x₂
    · -- Then x₁ = a₂, so a₁ + a₂ = a₃ + x₃ with a₁ ≠ a₃ and a₁ ≠ x₃ (since a₂ ≠ a₃)
      have h1x3 : a₁ ≠ x₃ := by omega
      have ha₃_mem : a₃ ∈ x2612_11282_NS S a₁ :=
        ⟨hD ha₃, Or.inr ⟨x₁, x₃, x₃, hx₁, hx₃, hx₃, Or.inr ⟨hs13, h13, h1x3⟩⟩⟩
      have ha₃_self : a₃ ∈ x2612_11282_NS S a₃ := ⟨hD ha₃, Or.inl rfl⟩
      exact Set.disjoint_left.mp (hsep a₁ ha₁ a₃ ha₃ h13) ha₃_mem ha₃_self
    · have ha₂_mem : a₂ ∈ x2612_11282_NS S a₁ :=
        ⟨hD ha₂, Or.inr ⟨x₁, x₂, x₂, hx₁, hx₂, hx₂, Or.inr ⟨hs12, h12, h1x2⟩⟩⟩
      have ha₂_self : a₂ ∈ x2612_11282_NS S a₂ := ⟨hD ha₂, Or.inl rfl⟩
      exact Set.disjoint_left.mp (hsep a₁ ha₁ a₂ ha₂ h12) ha₂_mem ha₂_self
end

-- forge:entry x2612_11282_lem2_1 kind=proved origin=paper
section
/- Lemma 2.1 -/
theorem x2612_11282_lem2_1 (A D : Set ℕ) (hA : ∀ a ∈ A, 0 < a) (hD : D ⊆ A) (n j : ℕ)
    (hn : 0 < n) (hj : 0 < j) :
    n ∈ x2612_11282_sigma j (A \ D) ↔
      n + j ∈ x2612_11282_hsum j (({1} ∪ ((· + 1) '' A)) \ ((· + 1) '' D)) := by
  set S' : Set ℕ := ({1} ∪ ((· + 1) '' A)) \ ((· + 1) '' D)
  have h1_mem : 1 ∈ S' := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro ⟨d, hd, heq⟩
    dsimp only at heq
    have := hA d (hD hd)
    omega
  constructor
  · rintro ⟨i, hi1, hij, f, hf, hsum⟩
    let g : Fin j → ℕ := fun k => if hk : (k : ℕ) < i then f ⟨k, hk⟩ + 1 else 1
    refine ⟨g, ?_, ?_⟩
    · intro k
      dsimp only [g]
      split_ifs with hk
      · obtain ⟨hfa, hfd⟩ := hf ⟨k, hk⟩
        refine ⟨Or.inr ⟨f ⟨k, hk⟩, hfa, rfl⟩, ?_⟩
        rintro ⟨d, hd, heq⟩
        dsimp only at heq
        have : d = f ⟨k, hk⟩ := by omega
        exact hfd (this ▸ hd)
      · exact h1_mem
    · have hsplit : Finset.univ.sum g =
          (Finset.univ.filter (fun k : Fin j => (k : ℕ) < i)).sum g +
          (Finset.univ.filter (fun k : Fin j => ¬ (k : ℕ) < i)).sum g :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ g).symm
      rw [hsplit]
      have h1 : (Finset.univ.filter (fun k : Fin j => (k : ℕ) < i)).sum g = Finset.univ.sum (fun t : Fin i => f t + 1) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _
          refine ⟨⟨t.1, lt_of_lt_of_le t.2 hij⟩, ?_, by ext; rfl⟩
          simp [t.2]
        · intro k hk
          have hki : (k : ℕ) < i := (Finset.mem_filter.mp hk).2
          simp [g, hki]
      have h2 : (Finset.univ.filter (fun k : Fin j => ¬ (k : ℕ) < i)).sum g = j - i := by
        have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin j => ¬ (k : ℕ) < i), g k = 1 := by
          intro k hk
          have hki : ¬ (k : ℕ) < i := (Finset.mem_filter.mp hk).2
          simp [g, hki]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard_lt : (Finset.univ.filter (fun k : Fin j => (k : ℕ) < i)).card = i := by
          have : Finset.card (Finset.univ.filter (fun k : Fin j => (k : ℕ) < i)) = Finset.card (Finset.univ : Finset (Fin i)) := by
            refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hij⟩, by simp [t.2], by ext; rfl⟩
          simpa using this
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin j))) (fun k : Fin j => (k : ℕ) < i)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        omega
      rw [h1, h2, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
  · rintro ⟨g, hg, hsum⟩
    let T := Finset.univ.filter (fun k : Fin j => g k ≠ 1)
    have hT_le : T.card ≤ j := by
      calc T.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = j := by simp
    have hsplit : Finset.univ.sum g = T.sum g + (Finset.univ.filter (fun k : Fin j => ¬ g k ≠ 1)).sum g :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ g).symm
    have hones : (Finset.univ.filter (fun k : Fin j => ¬ g k ≠ 1)).sum g = j - T.card := by
      have hc : ∀ k ∈ Finset.univ.filter (fun k : Fin j => ¬ g k ≠ 1), g k = 1 := by
        intro k hk; exact not_not.mp (Finset.mem_filter.mp hk).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin j))) (fun k : Fin j => g k ≠ 1)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      change T.card + (Finset.univ.filter (fun k : Fin j => ¬ g k ≠ 1)).card = j at htot
      omega
    have hT_pos : 1 ≤ T.card := by
      by_contra h0
      have hcard0 : T.card = 0 := by omega
      have hTe : T = ∅ := Finset.card_eq_zero.mp hcard0
      rw [hTe, Finset.sum_empty, zero_add, hones, hcard0, Nat.sub_zero] at hsplit
      omega
    have hT_ge2 : ∀ k ∈ T, 2 ≤ g k ∧ g k - 1 ∈ A \ D := by
      intro k hk
      have hne1 : g k ≠ 1 := (Finset.mem_filter.mp hk).2
      obtain ⟨hmem, hnotD⟩ := hg k
      rcases hmem with h1 | ⟨a, ha, heq⟩
      · exact absurd h1 hne1
      · dsimp only at heq
        have hapos := hA a ha
        refine ⟨by omega, ?_⟩
        have hsub : g k - 1 = a := by omega
        rw [hsub]
        refine ⟨ha, ?_⟩
        intro hd
        exact hnotD ⟨a, hd, heq⟩
    refine ⟨T.card, hT_pos, hT_le, ?_⟩
    let e := T.equivFin
    refine ⟨fun t => g (e.symm t).1 - 1, ?_, ?_⟩
    · intro t
      exact (hT_ge2 (e.symm t).1 (e.symm t).2).2
    · have hsum_sub : Finset.univ.sum (fun t : Fin T.card => g (e.symm t).1 - 1) + T.card = T.sum g := by
        have h1 : Finset.univ.sum (fun t : Fin T.card => g (e.symm t).1 - 1) + T.card =
            Finset.univ.sum (fun t : Fin T.card => (g (e.symm t).1 - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        rw [h1]
        have h2 : Finset.univ.sum (fun t : Fin T.card => (g (e.symm t).1 - 1) + 1) =
            Finset.univ.sum (fun t : Fin T.card => g (e.symm t).1) := by
          apply Finset.sum_congr rfl
          intro t _
          have := (hT_ge2 (e.symm t).1 (e.symm t).2).1
          omega
        rw [h2]
        refine Finset.sum_bij (fun t _ => (e.symm t).1) ?_ ?_ ?_ ?_
        · intro t _; exact (e.symm t).2
        · intro t₁ _ t₂ _ heq
          have : e.symm t₁ = e.symm t₂ := Subtype.ext heq
          exact e.symm.injective this
        · intro k hk
          exact ⟨e ⟨k, hk⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      omega
end

-- forge:entry x2612_11282_lem2_2_exist kind=proved origin=paper
section
/- Lemma 2.2 (existence) -/
lemma x2612_11282_lem2_2_exist_aux1 (S : Set ℕ) {a x : ℕ} (ha : a ∈ S) (hx : x ∈ x2612_11282_NS S a) :
    a ∈ x2612_11282_NS S x := by
  obtain ⟨hxS, hcase⟩ := hx
  refine ⟨ha, ?_⟩
  rcases hcase with rfl | ⟨b, c, d, hb, hc, hd, h1 | h2⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨b, c, d, hb, hc, hd, Or.inl ⟨by omega, ?_, ?_⟩⟩
    · intro hxc; subst hxc; omega
    · intro hxd; subst hxd; omega
  · refine Or.inr ⟨d, b, b, hd, hb, hb, Or.inr ⟨by omega, Ne.symm h2.2.1, ?_⟩⟩
    intro hxb; subst hxb; omega

theorem x2612_11282_lem2_2_exist (S B : Set ℕ) (hfin : ∀ a ∈ S, (x2612_11282_NS S a).Finite)
    (hB : B ⊆ S) (hBinf : B.Infinite) :
    ∃ D : Finset ℕ, (D : Set ℕ) ⊆ B ∧ D.card = 3 ∧
      ∀ a ∈ D, ∀ a' ∈ D, a ≠ a' → Disjoint (x2612_11282_NS S a) (x2612_11282_NS S a') := by
  have hbad_fin : ∀ a ∈ S, (⋃ x ∈ x2612_11282_NS S a, x2612_11282_NS S x).Finite := by
    intro a ha
    exact (hfin a ha).biUnion fun x hx => hfin x hx.1
  obtain ⟨a₁, ha₁⟩ := hBinf.nonempty
  let B₁ := B \ (⋃ x ∈ x2612_11282_NS S a₁, x2612_11282_NS S x)
  have hB₁_inf : B₁.Infinite := hBinf.diff (hbad_fin a₁ (hB ha₁))
  obtain ⟨a₂, ha₂⟩ := hB₁_inf.nonempty
  let B₂ := B₁ \ (⋃ x ∈ x2612_11282_NS S a₂, x2612_11282_NS S x)
  have hB₂_inf : B₂.Infinite := hB₁_inf.diff (hbad_fin a₂ (hB ha₂.1))
  obtain ⟨a₃, ha₃⟩ := hB₂_inf.nonempty
  have hself : ∀ a ∈ S, a ∈ x2612_11282_NS S a := fun a ha => ⟨ha, Or.inl rfl⟩
  have hdisj : ∀ a b : ℕ, a ∈ S → b ∈ S → b ∉ (⋃ x ∈ x2612_11282_NS S a, x2612_11282_NS S x) →
      Disjoint (x2612_11282_NS S a) (x2612_11282_NS S b) := by
    intro a b ha hb hnot
    rw [Set.disjoint_left]
    intro x hxa hxb
    apply hnot
    exact Set.mem_biUnion hxa (x2612_11282_lem2_2_exist_aux1 S hb hxb)
  have h12 : Disjoint (x2612_11282_NS S a₁) (x2612_11282_NS S a₂) :=
    hdisj a₁ a₂ (hB ha₁) (hB ha₂.1) ha₂.2
  have h13 : Disjoint (x2612_11282_NS S a₁) (x2612_11282_NS S a₃) :=
    hdisj a₁ a₃ (hB ha₁) (hB ha₃.1.1) ha₃.1.2
  have h23 : Disjoint (x2612_11282_NS S a₂) (x2612_11282_NS S a₃) :=
    hdisj a₂ a₃ (hB ha₂.1) (hB ha₃.1.1) ha₃.2
  have hne12 : a₁ ≠ a₂ := by
    intro heq; subst heq
    exact Set.disjoint_left.mp h12 (hself a₁ (hB ha₁)) (hself a₁ (hB ha₁))
  have hne13 : a₁ ≠ a₃ := by
    intro heq; subst heq
    exact Set.disjoint_left.mp h13 (hself a₁ (hB ha₁)) (hself a₁ (hB ha₁))
  have hne23 : a₂ ≠ a₃ := by
    intro heq; subst heq
    exact Set.disjoint_left.mp h23 (hself a₂ (hB ha₂.1)) (hself a₂ (hB ha₂.1))
  refine ⟨{a₁, a₂, a₃}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha₁
    · exact ha₂.1
    · exact ha₃.1.1
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h12
    · exact h13
    · exact h12.symm
    · exact absurd rfl hxy
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hxy
end

-- forge:entry x2612_11282_eq5_1 kind=proved origin=paper
section
/- Eq. (5.1) (Dilation lemma) -/
theorem x2612_11282_eq5_1 (m : ℕ) (hm : 2 ≤ m) (C : Set ℕ) (hC : ∀ c ∈ C, 0 < c) (h1 : 1 ∈ C)
    (u j : ℕ) (hu : 0 < u) (hj : 0 < j) :
    m * u + m - 1 ∈ x2612_11282_sigma (m - 1 + j) ({1} ∪ ((m * ·) '' C)) ↔
      u ∈ x2612_11282_sigma j C := by
  set S : Set ℕ := {1} ∪ ((m * ·) '' C)
  have h1S : 1 ∈ S := Or.inl rfl
  constructor
  · rintro ⟨i, hi1, hij, f, hf, hsum⟩
    let T := Finset.univ.filter (fun k : Fin i => f k = 1)
    let U := Finset.univ.filter (fun k : Fin i => f k ≠ 1)
    have hsplit : Finset.univ.sum f = T.sum f + U.sum f :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
    have hTsum : T.sum f = T.card := by
      rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.sum_const, smul_eq_mul, mul_one]
    have hU_mem : ∀ k ∈ U, ∃ c ∈ C, f k = m * c := by
      intro k hk
      have hne1 : f k ≠ 1 := (Finset.mem_filter.mp hk).2
      rcases hf k with h1' | ⟨c, hc, heq⟩
      · exact absurd h1' hne1
      · exact ⟨c, hc, heq.symm⟩
    have hU_dvd : m ∣ U.sum f := by
      refine Finset.dvd_sum fun k hk => ?_
      obtain ⟨c, _, heq⟩ := hU_mem k hk
      exact ⟨c, heq⟩
    obtain ⟨qU, hqU⟩ := hU_dvd
    have htot_card : T.card + U.card = i := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin i))) (fun k : Fin i => f k = 1)
      simpa using this
    -- T.card + m * qU = m * u + m - 1 -> T.card ≡ m - 1 (mod m), so T.card = m - 1 + l * m
    have hmod : (T.card + 1) % m = 0 := by
      have hm_u : m * (u + 1) = m * u + m := by ring
      have h1' : T.card + 1 + m * qU = m * (u + 1) := by omega
      have hdvd : m ∣ T.card + 1 := ⟨u + 1 - qU, by
        have : qU ≤ u + 1 := by nlinarith
        zify [this]; linarith⟩
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hT_ge : m - 1 ≤ T.card := by
      by_contra hlt
      have hpos : 0 < T.card + 1 := by omega
      have hltm : T.card + 1 < m := by omega
      have : (T.card + 1) % m = T.card + 1 := Nat.mod_eq_of_lt hltm
      omega
    obtain ⟨l, hl⟩ : ∃ l : ℕ, T.card = m - 1 + l * m := by
      have hdvd : m ∣ T.card + 1 := Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨r, hr⟩ := hdvd
      have hr1 : 1 ≤ r := by
        rcases r with _ | r
        · simp at hr
        · omega
      refine ⟨r - 1, ?_⟩
      have : m * r = m * (r - 1) + m := by zify [hr1]; ring
      have hcomm : (r - 1) * m = m * (r - 1) := mul_comm _ _
      omega
    have hu_eq : u = qU + l := by
      have : m * (qU + l) = m * u := by
        have hmu1 : 1 ≤ m * u + m := by omega
        zify [hmu1, (by omega : 1 ≤ m)] at hsum hsplit hTsum hqU hl ⊢
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this.symm
    have hUl_le : U.card + l ≤ j := by
      -- U.card + m - 1 + l * m = i <= m - 1 + j -> U.card + l * m <= j -> U.card + l <= j
      have : l ≤ l * m := Nat.le_mul_of_pos_right l (by omega)
      omega
    have hUl_pos : 1 ≤ U.card + l := by
      by_contra h0
      have hU0 : U.card = 0 := by omega
      have hl0 : l = 0 := by omega
      have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
      rw [hUe, Finset.sum_empty] at hqU
      have hqU0 : qU = 0 := by
        rcases mul_eq_zero.mp hqU.symm with hm0 | hq0
        · omega
        · exact hq0
      omega
    refine ⟨U.card + l, hUl_pos, hUl_le, ?_⟩
    let e := U.equivFin
    let g : Fin (U.card + l) → ℕ := fun t =>
      if ht : (t : ℕ) < U.card then f (e.symm ⟨t, ht⟩).1 / m else 1
    refine ⟨g, ?_, ?_⟩
    · intro t
      dsimp only [g]
      split_ifs with ht
      · obtain ⟨c, hc, heq⟩ := hU_mem (e.symm ⟨t, ht⟩).1 (e.symm ⟨t, ht⟩).2
        rw [heq, Nat.mul_div_cancel_left c (by omega)]
        exact hc
      · exact h1
    · have hsum_g : Finset.univ.sum g = qU + l := by
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (U.card + l)))
          (fun t => (t : ℕ) < U.card) g).symm
        rw [hsp]
        have hpart1 : (Finset.univ.filter (fun t : Fin (U.card + l) => (t : ℕ) < U.card)).sum g = qU := by
          have hmul : m * (Finset.univ.filter (fun t : Fin (U.card + l) => (t : ℕ) < U.card)).sum g = m * qU := by
            rw [Finset.mul_sum, ← hqU]
            refine Finset.sum_bij (fun t ht => (e.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩).1) ?_ ?_ ?_ ?_
            · intro t ht; exact (e.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩).2
            · intro t₁ ht₁ t₂ ht₂ heq
              have hsub : e.symm ⟨t₁.1, (Finset.mem_filter.mp ht₁).2⟩ = e.symm ⟨t₂.1, (Finset.mem_filter.mp ht₂).2⟩ :=
                Subtype.ext heq
              have hfin := e.symm.injective hsub
              exact Fin.ext (by simpa using congrArg Fin.val hfin)
            · intro k hk
              refine ⟨⟨(e ⟨k, hk⟩).1, lt_of_lt_of_le (e ⟨k, hk⟩).2 (Nat.le_add_right _ _)⟩, ?_, by simp⟩
              simp [(e ⟨k, hk⟩).2]
            · intro t ht
              have hlt : (t : ℕ) < U.card := (Finset.mem_filter.mp ht).2
              simp only [g, dif_pos hlt]
              obtain ⟨c, _, heq⟩ := hU_mem (e.symm ⟨t.1, hlt⟩).1 (e.symm ⟨t.1, hlt⟩).2
              rw [heq, Nat.mul_div_cancel_left c (by omega)]
          exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
        have hpart2 : (Finset.univ.filter (fun t : Fin (U.card + l) => ¬ (t : ℕ) < U.card)).sum g = l := by
          have hc : ∀ t ∈ Finset.univ.filter (fun t : Fin (U.card + l) => ¬ (t : ℕ) < U.card), g t = 1 := by
            intro t ht; dsimp only [g]; rw [dif_neg (Finset.mem_filter.mp ht).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
          have hcard1 : (Finset.univ.filter (fun t : Fin (U.card + l) => (t : ℕ) < U.card)).card = U.card := by
            have : (Finset.univ.filter (fun t : Fin (U.card + l) => (t : ℕ) < U.card)).card =
                (Finset.univ : Finset (Fin U.card)).card := by
              refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro t₁ _ t₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro s _; exact ⟨⟨s.1, lt_of_lt_of_le s.2 (Nat.le_add_right _ _)⟩, by simp [s.2], by ext; rfl⟩
            simpa using this
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (U.card + l))))
            (fun t => (t : ℕ) < U.card)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          omega
        rw [hpart1, hpart2]
      rw [hsum_g, ← hu_eq]
  · rintro ⟨i, hi1, hij, f, hf, hsum⟩
    refine ⟨i + (m - 1), by omega, by omega, ?_⟩
    let g : Fin (i + (m - 1)) → ℕ := fun k => if hk : (k : ℕ) < i then m * f ⟨k, hk⟩ else 1
    refine ⟨g, ?_, ?_⟩
    · intro k
      dsimp only [g]
      split_ifs with hk
      · exact Or.inr ⟨f ⟨k, hk⟩, hf ⟨k, hk⟩, rfl⟩
      · exact h1S
    · have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (i + (m - 1))))
        (fun k => (k : ℕ) < i) g).symm
      rw [hsp]
      have hpart1 : (Finset.univ.filter (fun k : Fin (i + (m - 1)) => (k : ℕ) < i)).sum g = m * u := by
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 (Nat.le_add_right _ _)⟩, by simp [t.2], by ext; rfl⟩
        · intro k hk; simp only [g, dif_pos (Finset.mem_filter.mp hk).2]
      have hpart2 : (Finset.univ.filter (fun k : Fin (i + (m - 1)) => ¬ (k : ℕ) < i)).sum g = m - 1 := by
        have hc : ∀ k ∈ Finset.univ.filter (fun k : Fin (i + (m - 1)) => ¬ (k : ℕ) < i), g k = 1 := by
          intro k hk; dsimp only [g]; rw [dif_neg (Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard1 : (Finset.univ.filter (fun k : Fin (i + (m - 1)) => (k : ℕ) < i)).card = i := by
          have : (Finset.univ.filter (fun k : Fin (i + (m - 1)) => (k : ℕ) < i)).card =
              (Finset.univ : Finset (Fin i)).card := by
            refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 (Nat.le_add_right _ _)⟩, by simp [t.2], by ext; rfl⟩
          simpa using this
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (i + (m - 1)))))
          (fun k => (k : ℕ) < i)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        omega
      rw [hpart1, hpart2]
      omega
end

-- forge:entry x2612_10649_isC kind=definition origin=definition
section
/- Two-color partition predicate C(k, m, n) -/
def x2612_10649_isC (k m n : ℕ) (beta gamma : Multiset ℕ) : Prop :=
  beta.sum + gamma.sum = n ∧
  (∀ x ∈ beta, 0 < x) ∧ (∀ x ∈ gamma, 0 < x) ∧
  (∃ s : ℕ, Odd s ∧ m ≤ beta.count s ∧
    (∀ x ∈ beta, s ≤ x) ∧ (∀ x ∈ gamma, s ≤ x) ∧
    (∀ x ∈ beta, Even x → s + 2 * k - 1 ≤ x)) ∧
  (∀ x : ℕ, Even x → beta.count x ≤ 1 ∧ gamma.count x ≤ 1)
end

-- forge:entry x2612_10649_Cprime kind=definition origin=definition
section
/- Weighted count C'(k, m, n) by (-1)^(e_b + e_g) -/
noncomputable def x2612_10649_Cprime (k m n : ℕ) : ℤ :=
  letI := Classical.decPred (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)
  (Finset.univ.filter (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)).sum (fun p =>
    (-1 : ℤ) ^ ((p.2.1.parts.filter Even).card + (p.2.2.parts.filter Even).card))
end

-- forge:entry x2612_10649_A kind=definition origin=definition
section
/- Weighted count A(k, m, n) by (-1)^(e_g) -/
noncomputable def x2612_10649_A (k m n : ℕ) : ℤ :=
  letI := Classical.decPred (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)
  (Finset.univ.filter (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)).sum (fun p =>
    (-1 : ℤ) ^ (p.2.2.parts.filter Even).card)
end

-- forge:entry x2612_10649_B kind=definition origin=definition
section
/- Weighted count B(k, m, n) by (-1)^(e_b) -/
noncomputable def x2612_10649_B (k m n : ℕ) : ℤ :=
  letI := Classical.decPred (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)
  (Finset.univ.filter (fun p : (a : Fin (n + 1)) × Nat.Partition a.1 × Nat.Partition (n - a.1) =>
    x2612_10649_isC k m n p.2.1.parts p.2.2.parts)).sum (fun p =>
    (-1 : ℤ) ^ (p.2.1.parts.filter Even).card)
end

-- forge:entry x2612_11282_sec1_k1 kind=proved origin=paper
section
/- Section 1 (k = 1 case) -/
theorem x2612_11282_sec1_k1 (a : ℕ) (ha : 0 < a) (A : Set ℕ) (hA : ∀ n : ℕ, a ≤ n → n ∈ A)
    (n : ℕ) (hn : 2 * a + 2 ≤ n) :
    n ∈ x2612_11282_hsum 2 (A \ {x : ℕ | ∃ t : ℕ, 1 ≤ t ∧ x = a + 2 * t}) := by
  set B : Set ℕ := {x : ℕ | ∃ t : ℕ, 1 ≤ t ∧ x = a + 2 * t}
  have ha_mem : a ∈ A \ B := by
    refine ⟨hA a le_rfl, ?_⟩
    rintro ⟨t, ht, heq⟩; omega
  have ha1_mem : a + 1 ∈ A \ B := by
    refine ⟨hA (a + 1) (by omega), ?_⟩
    rintro ⟨t, ht, heq⟩; omega
  by_cases hpar : Even (n - 2 * a)
  · refine ⟨fun i : Fin 2 => match i with | ⟨0, _⟩ => a + 1 | ⟨1, _⟩ => n - a - 1, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ha1_mem
      · refine ⟨hA (n - a - 1) (by omega), ?_⟩
        rintro ⟨t, ht, heq⟩
        dsimp only at heq
        obtain ⟨k, hk⟩ := hpar
        omega
    · simp only [Fin.sum_univ_two]
      omega
  · refine ⟨fun i : Fin 2 => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => n - a, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ha_mem
      · refine ⟨hA (n - a) (by omega), ?_⟩
        rintro ⟨t, ht, heq⟩
        dsimp only at heq
        apply hpar
        exact ⟨t, by omega⟩
    · simp only [Fin.sum_univ_two]
      omega
end

-- forge:entry x2612_10649_empty_small kind=proved origin=paper
section
/- Section 5 (empty set for n < m) -/
theorem x2612_10649_empty_small (k m n : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hnm : n < m) :
    x2612_10649_Cprime k m n = 0 := by
  classical
  unfold x2612_10649_Cprime
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  have hC : x2612_10649_isC k m n p.2.1.parts p.2.2.parts := (Finset.mem_filter.mp hp).2
  obtain ⟨hsum, _, _, ⟨s, hs_odd, hm_le, _, _, _⟩, _⟩ := hC
  have hs_pos : 1 ≤ s := by
    obtain ⟨t, rfl⟩ := hs_odd
    omega
  have hle : Multiset.replicate m s ≤ p.2.1.parts := Multiset.le_iff_count.mpr fun x => by
    by_cases hx : s = x
    · subst hx; simpa using hm_le
    · simp [Multiset.count_replicate, hx]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hge : m * s ≤ p.2.1.parts.sum := by
    rw [ht, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega
  have hms : m ≤ m * s := Nat.le_mul_of_pos_right m hs_pos
  omega
end

end Mathlib2
