/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1910_08265_design_reduction kind=proved origin=conjecture
section
/- Fundamental double-counting identity of t-designs (Sec. 1, eq. (1)). -/
theorem x1910_08265_design_reduction (v t k lam s : ℕ) (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) (B : Finset (Finset (Fin v))) (hD : x1910_08265_isTDesign B t k lam) (S : Finset (Fin v)) (hS : S.card = s) : (B.filter (fun b => S ⊆ b)).card * (k - s).choose (t - s) = lam * (v - s).choose (t - s) := by
  classical
  let Ts : Finset (Finset (Fin v)) := (Finset.powersetCard t (Finset.univ : Finset (Fin v))).filter (fun T => S ⊆ T)
  let Bs : Finset (Finset (Fin v)) := B.filter (fun b => S ⊆ b)
  have hlhs : ∑ b ∈ Bs, (Ts.filter (fun T => T ⊆ b)).card = Bs.card * (k - s).choose (t - s) := by
    have hpt : ∀ b ∈ Bs, (Ts.filter (fun T => T ⊆ b)).card = (k - s).choose (t - s) := by
      intro b hb
      simp only [Bs, Finset.mem_filter] at hb
      have hbk : b.card = k := hD.1 b hb.1
      have hbij : (Ts.filter (fun T => T ⊆ b)).card = (Finset.powersetCard (t - s) (b \ S)).card := by
        refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
        · intro T hT
          simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff hT.2 (Finset.Subset.refl S), by rw [Finset.card_sdiff_of_subset hT.1.2, hT.1.1, hS]⟩
        · intro T1 hT1 T2 hT2 heq
          simp only [Ts, Finset.mem_filter] at hT1 hT2
          rw [← Finset.sdiff_union_of_subset hT1.1.2, ← Finset.sdiff_union_of_subset hT2.1.2, heq]
        · intro U hU
          rw [Finset.mem_powersetCard] at hU
          have hdisj : Disjoint U S := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
          refine ⟨U ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          refine ⟨⟨?_, Finset.subset_union_right⟩, Finset.union_subset (hU.1.trans Finset.sdiff_subset) hb.2⟩
          rw [Finset.card_union_of_disjoint hdisj, hU.2, hS]; omega
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hb.2, hbk, hS]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have hrhs : ∑ T ∈ Ts, (Bs.filter (fun b => T ⊆ b)).card = lam * (v - s).choose (t - s) := by
    have hpt : ∀ T ∈ Ts, (Bs.filter (fun b => T ⊆ b)).card = lam := by
      intro T hT
      simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      have heq : Bs.filter (fun b => T ⊆ b) = B.filter (fun b => T ⊆ b) := by
        ext b; simp only [Bs, Finset.mem_filter]
        exact ⟨fun ⟨⟨hbB, _⟩, hTb⟩ => ⟨hbB, hTb⟩, fun ⟨hbB, hTb⟩ => ⟨⟨hbB, hT.2.trans hTb⟩, hTb⟩⟩
      rw [heq]
      exact hD.2 T hT.1
    have hTscard : Ts.card = (v - s).choose (t - s) := by
      have hbij : Ts.card = (Finset.powersetCard (t - s) ((Finset.univ : Finset (Fin v)) \ S)).card := by
        refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
        · intro T hT
          simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) (Finset.Subset.refl S), by rw [Finset.card_sdiff_of_subset hT.2, hT.1, hS]⟩
        · intro T1 hT1 T2 hT2 heq
          simp only [Ts, Finset.mem_filter] at hT1 hT2
          rw [← Finset.sdiff_union_of_subset hT1.2, ← Finset.sdiff_union_of_subset hT2.2, heq]
        · intro U hU
          rw [Finset.mem_powersetCard] at hU
          have hdisj : Disjoint U S := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
          refine ⟨U ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hU.2, hS]; omega, Finset.subset_union_right⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hTscard, mul_comm]
  have hdouble : ∑ b ∈ Bs, (Ts.filter (fun T => T ⊆ b)).card = ∑ T ∈ Ts, (Bs.filter (fun b => T ⊆ b)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  linarith
end

-- forge:entry x1910_08265_block_count kind=proved origin=conjecture
section
/- Special case s = 0 of eq. (1) giving the total number of blocks b. -/
theorem x1910_08265_block_count (v t k lam : ℕ) (htk : t ≤ k) (hkv : k ≤ v) (B : Finset (Finset (Fin v))) (hD : x1910_08265_isTDesign B t k lam) : B.card * k.choose t = lam * v.choose t := by
  have h := x1910_08265_design_reduction v t k lam 0 (Nat.zero_le t) htk hkv B hD ∅ rfl
  simpa using h
end

-- forge:entry x1401_1745_pst_phase_unit kind=proved origin=conjecture
section
/- Unitarity forces |λ| = 1 in perfect state transfer (Sec. 2, line 76). -/
theorem x1401_1745_pst_phase_unit (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1) (u v : Fin n) (lam : ℂ) (hpst : U.mulVec (Pi.single u 1) = lam • Pi.single v 1) : ‖lam‖ = 1 := by
  have hcol : ∀ i : Fin n, U i u = if i = v then lam else 0 := by
    intro i
    have hi := congrFun hpst i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [Finset.sum_eq_single u] at hi
    · simp only [Pi.single_apply, ↓reduceIte, mul_one] at hi
      simpa [mul_ite, mul_one, mul_zero] using hi
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hdiag : (U.conjTranspose * U) u u = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ i : Fin n, star (U i u) * U i u = star lam * lam := by
    rw [Finset.sum_eq_single v]
    · simp [hcol v]
    · intro i _ hi; simp [hcol i, hi]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  simp only [Matrix.conjTranspose_apply] at hdiag
  rw [hsum] at hdiag
  have hre := congrArg Complex.re hdiag
  have hnsq : ‖lam‖ ^ 2 = 1 := by
    have h1 : Complex.normSq lam = (star lam * lam).re := by
      simp [Complex.normSq_apply, Complex.mul_re, sq]
    rw [← Complex.sq_norm] at h1
    rw [h1, hre]; simp
  nlinarith [norm_nonneg lam]
end

-- forge:entry x1401_1745_pst_symm kind=proved origin=conjecture
section
/- Symmetry of uv-PST (Sec. 2, line 76). -/
theorem x1401_1745_pst_symm (n : ℕ) (U : ℝ → Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (hsym : (U τ).transpose = U τ) (huni : (U τ).conjTranspose * U τ = 1) (u v : Fin n) (hpst : x1401_1745_hasPST U u v τ) : x1401_1745_hasPST U v u τ := by
  obtain ⟨huv, lam, hlam⟩ := hpst
  refine ⟨huv.symm, lam, ?_⟩
  have hnorm : ‖lam‖ = 1 := x1401_1745_pst_phase_unit n (U τ) huni u v lam hlam
  have hvu : U τ v u = lam := by
    have hv := congrFun hlam v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one] at hv
    rw [Finset.sum_eq_single u] at hv
    · simpa [Pi.single_apply] using hv
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have huv_entry : U τ u v = lam := by
    have h := congrFun (congrFun hsym u) v
    simpa [Matrix.transpose_apply, hvu] using h.symm
  have hdiag : (U τ).conjTranspose * U τ = 1 := huni
  have hcolv : ∑ i : Fin n, ‖U τ i v‖ ^ 2 = 1 := by
    have hd : ((U τ).conjTranspose * U τ) v v = 1 := by rw [hdiag]; simp
    rw [Matrix.mul_apply] at hd
    have hre := congrArg Complex.re hd
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : Complex.normSq (U τ i v) = (star (U τ i v) * U τ i v).re := by
      simp [Complex.normSq_apply, Complex.mul_re, sq]
    rw [← Complex.sq_norm] at h1
    exact h1
  have hzero : ∀ i : Fin n, i ≠ u → U τ i v = 0 := by
    intro i hi
    have hsplit : ∑ j : Fin n, ‖U τ j v‖ ^ 2 = ‖U τ u v‖ ^ 2 + ∑ j ∈ Finset.univ.erase u, ‖U τ j v‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun j => ‖U τ j v‖ ^ 2) (Finset.mem_univ u)).symm
    rw [hsplit, huv_entry, hnorm, one_pow] at hcolv
    have hrest0 : ∑ j ∈ Finset.univ.erase u, ‖U τ j v‖ ^ 2 = 0 := by linarith
    have hi_mem : i ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hi0 : ‖U τ i v‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖U τ j v‖)).mp hrest0 i hi_mem
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hi0)
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one]
    by_cases hiu : i = u
    · subst hiu; simp [huv_entry]
    · simp [hiu, hzero i hiu]
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro hv; exact absurd (Finset.mem_univ v) hv
end

-- forge:entry x1105_3220_basis_equicard kind=proved origin=conjecture
section
/- Equicardinality of matroid bases (Sec. 1.2, line 227). -/
theorem x1105_3220_basis_equicard (n : ℕ) (I : Finset (Finset (Fin n))) (hM : x1105_3220_isMatroid I) (B1 B2 : Finset (Fin n)) (h1 : B1 ∈ I ∧ ∀ C ∈ I, B1 ⊆ C → C = B1) (h2 : B2 ∈ I ∧ ∀ C ∈ I, B2 ⊆ C → C = B2) : B1.card = B2.card := by
  rcases lt_trichotomy B1.card B2.card with hlt | heq | hgt
  · obtain ⟨a, ha, hins⟩ := hM.2.2 B2 h2.1 B1 h1.1 hlt
    have ha_not : a ∉ B1 := (Finset.mem_sdiff.mp ha).2
    have heq1 := h1.2 (insert a B1) hins (Finset.subset_insert a B1)
    exact absurd (heq1 ▸ Finset.mem_insert_self a B1) ha_not
  · exact heq
  · obtain ⟨a, ha, hins⟩ := hM.2.2 B1 h1.1 B2 h2.1 hgt
    have ha_not : a ∉ B2 := (Finset.mem_sdiff.mp ha).2
    have heq2 := h2.2 (insert a B2) hins (Finset.subset_insert a B2)
    exact absurd (heq2 ▸ Finset.mem_insert_self a B2) ha_not
end

-- forge:entry x1105_3220_uniform_matroid kind=proved origin=conjecture
section
/- Canonical uniform matroid example. -/
theorem x1105_3220_uniform_matroid (n k : ℕ) : x1105_3220_isMatroid ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ k)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro A hA B hBA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact (Finset.card_le_card hBA).trans hA
  · intro A hA B hB hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    have hne : (A \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp h0
      have := Finset.card_le_card hsub
      omega
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2]
    omega
end

-- forge:entry x1910_08265_complete_design kind=proved origin=conjecture
section
/- Complete design example in Sec. 1 (line 65). -/
theorem x1910_08265_complete_design (v k : ℕ) : x1910_08265_isTDesign (Finset.powersetCard k (Finset.univ : Finset (Fin v))) k k 1 := by
  refine ⟨fun b hb => (Finset.mem_powersetCard.mp hb).2, fun T hT => ?_⟩
  have heq : (Finset.powersetCard k (Finset.univ : Finset (Fin v))).filter (fun b => T ⊆ b) = {T} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hTb⟩
      exact (Finset.eq_of_subset_of_card_le hTb (by omega)).symm
    · rintro rfl; exact ⟨hT, Finset.Subset.refl b⟩
  rw [heq, Finset.card_singleton]
end

-- forge:entry x1401_1745_pst_periodic kind=proved origin=conjecture
section
/- Periodicity at time 2τ induced by uv-PST at time τ (Sec. 2, line 82). -/
theorem x1401_1745_pst_periodic (n : ℕ) (U : ℝ → Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (h2 : U (2 * τ) = U τ * U τ) (hsym : (U τ).transpose = U τ) (huni : (U τ).conjTranspose * U τ = 1) (u v : Fin n) (hpst : x1401_1745_hasPST U u v τ) : ∃ μ : ℂ, ‖μ‖ = 1 ∧ (U (2 * τ)).mulVec (Pi.single u 1) = μ • Pi.single u 1 := by
  have hpst_vu := x1401_1745_pst_symm n U τ hsym huni u v hpst
  obtain ⟨_, lam, hlam⟩ := hpst
  obtain ⟨_, lam', hlam'⟩ := hpst_vu
  have h1 : ‖lam‖ = 1 := x1401_1745_pst_phase_unit n (U τ) huni u v lam hlam
  have h2n : ‖lam'‖ = 1 := x1401_1745_pst_phase_unit n (U τ) huni v u lam' hlam'
  refine ⟨lam * lam', by rw [norm_mul, h1, h2n, one_mul], ?_⟩
  rw [h2, ← Matrix.mulVec_mulVec, hlam, Matrix.mulVec_smul, hlam', smul_smul]
end

-- forge:entry x1007_1378_maximal_indep_exists kind=proved origin=conjecture
section
/- Greedy inclusion-maximal independent set construction (Sec. 1.1, line 81). -/
theorem x1007_1378_maximal_indep_exists (n : ℕ) (G : SimpleGraph (Fin n)) : ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ∀ v : Fin n, v ∉ I → ¬ G.IsIndepSet ((insert v I : Finset (Fin n)) : Set (Fin n)) := by
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => G.IsIndepSet (I : Set (Fin n)))
  have hne : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hIS
  refine ⟨I, hIS, fun v hv hins => ?_⟩
  have hle := hmax (insert v I) (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hins)
  rw [Finset.card_insert_of_notMem hv] at hle
  omega
end

-- forge:entry x1007_1378_greedy_bound kind=proved origin=conjecture
section
/- Fundamental lower bound on inclusion-maximal / greedy independent sets. -/
theorem x1007_1378_greedy_bound (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ d) : ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ n ≤ (d + 1) * I.card := by
  obtain ⟨I, hI, hmax⟩ := x1007_1378_maximal_indep_exists n G
  refine ⟨I, hI, ?_⟩
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ I.biUnion (fun u => insert u (G.neighborFinset u)) := by
    intro v _
    rw [Finset.mem_biUnion]
    by_cases hvI : v ∈ I
    · exact ⟨v, hvI, Finset.mem_insert_self v _⟩
    · have hnot := hmax v hvI
      have hex : ∃ u ∈ I, G.Adj u v := by
        by_contra hall
        push_neg at hall
        apply hnot
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haI
        · rcases hb with rfl | hbI
          · exact hab rfl
          · exact hall b hbI hadj.symm
        · rcases hb with rfl | hbI
          · exact hall a haI hadj
          · exact hI haI hbI hab hadj
      obtain ⟨u, huI, huv⟩ := hex
      exact ⟨u, huI, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv)⟩
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ (I.biUnion (fun u => insert u (G.neighborFinset u))).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ I, (insert u (G.neighborFinset u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ I, (d + 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have h1 : (insert u (G.neighborFinset u)).card ≤ (G.neighborFinset u).card + 1 := Finset.card_insert_le _ _
        rw [G.card_neighborFinset_eq_degree u] at h1
        have := hdeg u
        omega
    _ = (d + 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
end

end Mathlib2
