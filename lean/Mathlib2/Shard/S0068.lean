/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1010_4909_triAgreeing kind=definition origin=definition
section
/- A family F of graphs on Fin n is triangle-agreeing (Ellis-Filmus-Friedgut 1010.4909, Def. 1.3). -/
def x1010_4909_triAgreeing {n : ℕ} (F : Finset (SimpleGraph (Fin n))) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, ∃ u v w : Fin n,
    u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
    (G.Adj u v ↔ H.Adj u v) ∧ (G.Adj v w ↔ H.Adj v w) ∧ (G.Adj w u ↔ H.Adj w u)
end

-- forge:entry x1005_1392_overlapGe kind=definition origin=definition
section
/- A hypergraph E on Fin n has geometric overlap number in ℝ^d at least c (Fox et al. 1005.1392, Def. 1.1). -/
def x1005_1392_overlapGe {n d : ℕ} (E : Finset (Finset (Fin n))) (c : ℝ) : Prop :=
  ∀ f : Fin n → (Fin d → ℝ), ∃ p : Fin d → ℝ, ∃ S : Finset (Finset (Fin n)),
    S ⊆ E ∧ c * (E.card : ℝ) ≤ (S.card : ℝ) ∧
    ∀ e ∈ S, p ∈ convexHull ℝ (f '' (e : Set (Fin n)))
end

-- forge:entry x1606_08827_eh_compl kind=proved origin=conjecture
section
/- Complement symmetry of the Erdős-Hajnal property (Sec. 1). -/
theorem x1606_08827_eh_compl (k : ℕ) (H : SimpleGraph (Fin k)) : x1606_08827_hasEH H ↔ x1606_08827_hasEH Hᶜ := by
  have hdir : ∀ {k : ℕ} (H : SimpleGraph (Fin k)), x1606_08827_hasEH H → x1606_08827_hasEH Hᶜ := by
    intro k H ⟨δ, hδ, hall⟩
    refine ⟨δ, hδ, fun n G hfree => ?_⟩
    have hfree' : IsEmpty (H ↪g Gᶜ) := ⟨fun e => hfree.false ⟨e.toEmbedding, by
      intro a b
      rw [SimpleGraph.compl_adj]
      have h := e.map_rel_iff (a := a) (b := b)
      rw [SimpleGraph.compl_adj] at h
      by_cases hab : a = b
      · subst hab; simp
      · have hne : e a ≠ e b := fun heq => hab (e.injective heq)
        tauto⟩⟩
    obtain ⟨S, hS, hcard⟩ := hall n Gᶜ hfree'
    refine ⟨S, ?_, hcard⟩
    rcases hS with hcl | hind
    · right
      intro u hu v hv huv hadj
      exact (hcl hu hv huv).2 hadj
    · left
      intro u hu v hv huv
      by_contra hn
      exact hind hu hv huv ⟨huv, hn⟩
  exact ⟨hdir H, fun h => by simpa [compl_compl] using hdir Hᶜ h⟩
end

-- forge:entry x1010_4909_inter_implies_agree kind=proved origin=conjecture
section
/- Observation after Def. 1.3. -/
theorem x1010_4909_inter_implies_agree (n : ℕ) (F : Finset (SimpleGraph (Fin n))) (hF : x1010_4909_triIntersecting F) : x1010_4909_triAgreeing F := by
  intro G hG H hH
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := hF G hG H hH
  exact ⟨u, v, w, (G ⊓ H).ne_of_adj huv, (G ⊓ H).ne_of_adj hvw, (G ⊓ H).ne_of_adj hwu,
    ⟨fun _ => huv.2, fun _ => huv.1⟩, ⟨fun _ => hvw.2, fun _ => hvw.1⟩,
    ⟨fun _ => hwu.2, fun _ => hwu.1⟩⟩
end

-- forge:entry x1005_1392_overlap_le_one kind=proved origin=conjecture
section
/- Immediate upper bound from Def. 1.1. -/
theorem x1005_1392_overlap_le_one (n d : ℕ) (E : Finset (Finset (Fin n))) (c : ℝ) (hE : E.Nonempty) (hov : @x1005_1392_overlapGe n d E c) : c ≤ 1 := by
  obtain ⟨_, S, hSE, hcard, _⟩ := hov (fun _ _ => 0)
  have hle : (S.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hSE
  have hpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  nlinarith
end

-- forge:entry x1606_08827_thm1_3 kind=proved origin=conjecture
section
/- Theorem 1.3: every perfect graph on n vertices has a clique or stable set of size at least √n. -/
theorem x1606_08827_thm1_3 (n : ℕ) (G : SimpleGraph (Fin n)) (hperf : x1606_08827_isPerfect G) : ∃ S : Finset (Fin n), (G.IsClique (S : Set (Fin n)) ∨ G.IsIndepSet (S : Set (Fin n))) ∧ Real.sqrt (n : ℝ) ≤ (S.card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, Or.inl (by simp), by simp⟩
  obtain ⟨k, ⟨col⟩, C, -, hCcl, hCcard⟩ := hperf Finset.univ
  have hk : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    exact Fin.elim0 (col ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have hsum : ∑ i : Fin k, (Finset.univ.filter (fun v : Fin n => col ⟨v, Finset.mem_univ _⟩ = i)).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin k)))
      (f := fun v => col ⟨v, Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _)
    simpa using this.symm
  have hex : ∃ i : Fin k, n ≤ k * (Finset.univ.filter (fun v : Fin n => col ⟨v, Finset.mem_univ _⟩ = i)).card := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ i : Fin k, (Finset.univ.filter (fun v : Fin n => col ⟨v, Finset.mem_univ _⟩ = i)).card * k < ∑ _i : Fin k, n := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      intro i _
      have := hall i
      linarith
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    nlinarith
  obtain ⟨i, hi⟩ := hex
  set A := Finset.univ.filter (fun v : Fin n => col ⟨v, Finset.mem_univ _⟩ = i)
  have hAind : G.IsIndepSet (A : Set (Fin n)) := by
    intro u hu v hv huv hadj
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hne := col.valid (v := ⟨u, Finset.mem_univ _⟩) (w := ⟨v, Finset.mem_univ _⟩) hadj
    exact hne (hu.trans hv.symm)
  by_cases hC : Real.sqrt (n : ℝ) ≤ (C.card : ℝ)
  · exact ⟨C, Or.inl hCcl, hC⟩
  · refine ⟨A, Or.inr hAind, ?_⟩
    push_neg at hC
    have hC' : (k : ℝ) < Real.sqrt (n : ℝ) := by rwa [← hCcard]
    have hsq : (n : ℝ) ≤ (k : ℝ) * (A.card : ℝ) := by exact_mod_cast hi
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
end

-- forge:entry x1606_08827_sec2_small kind=proved origin=conjecture
section
/- Every graph on at most 2 vertices has the Erdős-Hajnal property (Sec. 2). -/
theorem x1606_08827_sec2_small (k : ℕ) (hk : k ≤ 2) (H : SimpleGraph (Fin k)) : x1606_08827_hasEH H := by
  refine ⟨1, by norm_num, fun n G hfree => ?_⟩
  interval_cases k
  · exfalso
    exact hfree.false ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun {a} => Fin.elim0 a⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, Or.inl (by simp), by simp⟩
    · exfalso
      refine hfree.false ⟨⟨fun _ => ⟨0, hn⟩, fun a b _ => Subsingleton.elim a b⟩, fun {a b} => ?_⟩
      have hab : a = b := Subsingleton.elim a b
      subst hab; simp
  · by_cases hadj : H.Adj 0 1
    · refine ⟨Finset.univ, Or.inr ?_, by simp⟩
      intro u _ v _ huv hGuv
      refine hfree.false ⟨⟨fun i => if i.val = 0 then u else v, ?_⟩, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [huv, huv.symm, hGuv, hGuv.symm, hadj, hadj.symm]
    · refine ⟨Finset.univ, Or.inl ?_, by simp⟩
      intro u _ v _ huv
      by_contra hGuv
      refine hfree.false ⟨⟨fun i => if i.val = 0 then u else v, ?_⟩, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro a b
        have h10 : ¬ H.Adj 1 0 := fun h => hadj h.symm
        have hGvu : ¬ G.Adj v u := fun h => hGuv h.symm
        fin_cases a <;> fin_cases b <;> simp [huv, huv.symm, hGuv, hGvu, hadj, h10]
end

-- forge:entry x1005_1392_intro_1d kind=proved origin=conjecture
section
/- Opening 1D geometric overlap argument via the median of f(V) (Sec. 1, paragraph 1). -/
theorem x1005_1392_intro_1d (n : ℕ) (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2) (α : ℝ) (hcut : ∀ A : Finset (Fin n), A.card = n / 2 → α * (E.card : ℝ) ≤ ((E.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))).card : ℝ)) : @x1005_1392_overlapGe n 1 E α := by
  classical
  intro f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE0 : E = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc := h2 e he
      have hle : e.card ≤ 0 := by simpa using Finset.card_le_univ e
      omega
    subst hE0
    exact ⟨0, ∅, Finset.Subset.refl _, by simp, by simp⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun v : Fin n => f v 0)
  let m : ℕ := n / 2
  have hm_lt : m < n := Nat.div_lt_self hn (by norm_num)
  let x : ℝ := f (σ ⟨m, hm_lt⟩) 0
  let p : Fin 1 → ℝ := fun _ => x
  let A : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => i.val < m)).map σ.toEmbedding
  have hAcard : A.card = m := by
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        have hk' : k < m := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_trans hk' hm_lt⟩, by simp [hk'], rfl⟩
    rw [hbij, Finset.card_range]
  have hle_x : ∀ u ∈ A, f u 0 ≤ x := by
    intro u hu
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact Tuple.monotone_sort (fun v : Fin n => f v 0) (show i ≤ ⟨m, hm_lt⟩ from Fin.mk_le_mk.mpr (le_of_lt hi))
  have hge_x : ∀ v ∉ A, x ≤ f v 0 := by
    intro v hv
    let i := σ.symm v
    have hi : ¬ (i.val < m) := by
      intro hlt
      apply hv
      simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      exact ⟨i, hlt, σ.apply_symm_apply v⟩
    have hge : (⟨m, hm_lt⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hi)
    have hmono := Tuple.monotone_sort (fun w : Fin n => f w 0) hge
    change x ≤ f (σ (σ.symm v)) 0 at hmono
    rwa [σ.apply_symm_apply] at hmono
  let S := E.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))
  refine ⟨p, S, Finset.filter_subset _ _, hcut A hAcard, ?_⟩
  intro e he
  simp only [S, Finset.mem_filter] at he
  obtain ⟨_, ⟨u, hu_e, hu_A⟩, ⟨v, hv_e, hv_A⟩⟩ := he
  have hfu : f u 0 ≤ x := hle_x u hu_A
  have hfv : x ≤ f v 0 := hge_x v hv_A
  have hsub : ({f u, f v} : Set (Fin 1 → ℝ)) ⊆ f '' (e : Set (Fin n)) := by
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨u, hu_e, rfl⟩
    · exact ⟨v, hv_e, rfl⟩
  apply convexHull_mono hsub
  rw [convexHull_pair]
  by_cases heq : f u 0 = f v 0
  · have hpx : p = f u := by ext i; fin_cases i; change x = f u 0; linarith
    rw [hpx]; exact left_mem_segment ℝ (f u) (f v)
  · have hlt : f u 0 < f v 0 := lt_of_le_of_ne (le_trans hfu hfv) heq
    let t : ℝ := (x - f u 0) / (f v 0 - f u 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext i; fin_cases i
    change (1 - t) * f u 0 + t * f v 0 = x
    dsimp only [t]
    have hne : f v 0 - f u 0 ≠ 0 := by linarith
    field_simp
    ring
end

-- forge:entry x1606_08827_conj_equiv kind=proved origin=conjecture
section
/- For any fixed H, H has the EH property iff every H-free graph has a perfect induced subgraph of size ≥ |V(G)|^ψ. -/
theorem x1606_08827_conj_equiv (k : ℕ) (H : SimpleGraph (Fin k)) : x1606_08827_hasEH H ↔ ∃ ψ : ℝ, 0 < ψ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsEmpty (H ↪g G) → ∃ (m : ℕ) (P : SimpleGraph (Fin m)), Nonempty (P ↪g G) ∧ x1606_08827_isPerfect P ∧ (n : ℝ) ^ ψ ≤ (m : ℝ) := by
  classical
  constructor
  · rintro ⟨δ, hδ, hall⟩
    refine ⟨δ, hδ, fun n G hfree => ?_⟩
    obtain ⟨S, hS, hcard⟩ := hall n G hfree
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let P : SimpleGraph (Fin S.card) := SimpleGraph.comap (fun i => (eS i).val) G
    have hemb : P ↪g G := ⟨⟨fun i => (eS i).val, fun a b h => eS.injective (Subtype.ext h)⟩, fun {a b} => Iff.rfl⟩
    refine ⟨S.card, P, ⟨hemb⟩, ?_, hcard⟩
    intro T
    rcases hS with hcl | hind
    · refine ⟨T.card, ⟨?_⟩, T, Finset.Subset.refl T, ?_, rfl⟩
      · let eT : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
        exact SimpleGraph.Coloring.mk eT (fun {u v} huv => eT.injective.ne (SimpleGraph.ne_of_adj _ huv))
      · intro u hu v hv huv
        exact hcl (eS u).2 (eS v).2 (fun h => huv (eS.injective (Subtype.ext h)))
    · rcases T.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
      · refine ⟨0, ⟨SimpleGraph.Coloring.mk (fun x => absurd x.2 (Finset.notMem_empty _)) (fun {u} => absurd u.2 (Finset.notMem_empty _))⟩, ∅, Finset.Subset.refl _, by simp, rfl⟩
      · refine ⟨1, ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {u v} huv => ?_)⟩, {t0}, Finset.singleton_subset_iff.mpr ht0, by simp, rfl⟩
        exfalso
        have hne : (eS u.val).val ≠ (eS v.val).val := fun h => (SimpleGraph.ne_of_adj _ huv) (Subtype.ext (eS.injective (Subtype.ext h)))
        exact hind (eS u.val).2 (eS v.val).2 hne huv
  · rintro ⟨ψ, hψ, hall⟩
    refine ⟨ψ / 2, by linarith, fun n G hfree => ?_⟩
    obtain ⟨m, P, ⟨emb⟩, hperf, hm⟩ := hall n G hfree
    obtain ⟨S, hS, hcard⟩ := x1606_08827_thm1_3 m P hperf
    let S' : Finset (Fin n) := S.map emb.toEmbedding
    have hS'card : S'.card = S.card := Finset.card_map _
    refine ⟨S', ?_, ?_⟩
    · rcases hS with hcl | hind
      · left
        intro u hu v hv huv
        simp only [S', Finset.mem_coe, Finset.mem_map] at hu hv
        obtain ⟨a, ha, rfl⟩ := hu
        obtain ⟨b, hb, rfl⟩ := hv
        have hab : a ≠ b := fun h => huv (congrArg emb h)
        exact (emb.map_rel_iff).mpr (hcl ha hb hab)
      · right
        intro u hu v hv huv hadj
        simp only [S', Finset.mem_coe, Finset.mem_map] at hu hv
        obtain ⟨a, ha, rfl⟩ := hu
        obtain ⟨b, hb, rfl⟩ := hv
        have hab : a ≠ b := fun h => huv (congrArg emb h)
        exact hind ha hb hab ((emb.map_rel_iff).mp hadj)
    · rw [hS'card]
      have h1 : (n : ℝ) ^ (ψ / 2) = Real.sqrt ((n : ℝ) ^ ψ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
        ring_nf
      rw [h1]
      exact (Real.sqrt_le_sqrt hm).trans hcard
end

-- forge:entry x1501_03129_complete_partite_edges kind=proved origin=conjecture
section
/- Exact edge count identity underlying eq. (3) in Sec. 2. -/
theorem x1501_03129_complete_partite_edges (n p : ℕ) (c : Fin n → Fin p) : open Classical in 2 * (x1501_03129_completePartite c).edgeFinset.card + ∑ i : Fin p, (Finset.univ.filter (fun v : Fin n => c v = i)).card ^ 2 = n ^ 2 := by
  classical
  have hdeg := (x1501_03129_completePartite c).sum_degrees_eq_twice_card_edges
  rw [← hdeg]
  have h1 : ∀ u : Fin n, (x1501_03129_completePartite c).degree u + (Finset.univ.filter (fun v : Fin n => c v = c u)).card = n := by
    intro u
    have hnd : (x1501_03129_completePartite c).neighborFinset u = Finset.univ.filter (fun v : Fin n => c u ≠ c v) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      simp [x1501_03129_completePartite]
    rw [← (x1501_03129_completePartite c).card_neighborFinset_eq_degree u, hnd]
    have hcompl : Finset.univ.filter (fun v : Fin n => c v = c u) = Finset.univ.filter (fun v : Fin n => ¬ (c u ≠ c v)) := by
      ext v; simp [eq_comm]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ u : Fin n, ((x1501_03129_completePartite c).degree u + (Finset.univ.filter (fun v : Fin n => c v = c u)).card) = n ^ 2 := by
    simp_rw [h1]
    simp [sq]
  rw [Finset.sum_add_distrib] at hsum
  have hfib : ∑ u : Fin n, (Finset.univ.filter (fun v : Fin n => c v = c u)).card = ∑ i : Fin p, (Finset.univ.filter (fun v : Fin n => c v = i)).card ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr : ∑ u ∈ Finset.univ.filter (fun x : Fin n => c x = i), (Finset.univ.filter (fun v : Fin n => c v = c u)).card =
        ∑ _u ∈ Finset.univ.filter (fun x : Fin n => c x = i), (Finset.univ.filter (fun v : Fin n => c v = i)).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [hu]
    rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
  linarith
end

-- forge:entry x1010_4909_extremal_exists kind=proved origin=conjecture
section
/- Tightness construction (Abstract & Theorem 1.2). -/
theorem x1010_4909_extremal_exists (n : ℕ) (hn : 3 ≤ n) : ∃ F : Finset (SimpleGraph (Fin n)), x1010_4909_triIntersecting F ∧ 8 * F.card = 2 ^ (n.choose 2) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1]
  have h12 : v1 ≠ v2 := by simp [v1, v2]
  have h20 : v2 ≠ v0 := by simp [v2, v0]
  let F : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (fun G => G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v0)
  refine ⟨F, ?_, ?_⟩
  · intro G hG H hH
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hG hH
    exact ⟨v0, v1, v2, ⟨hG.1, hH.1⟩, ⟨hG.2.1, hH.2.1⟩, ⟨hG.2.2, hH.2.2⟩⟩
  · let Eall : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
    let T : Finset (Sym2 (Fin n)) := {s(v0, v1), s(v1, v2), s(v2, v0)}
    have hEcard : Eall.card = n.choose 2 := by
      simpa [Eall] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hTsub : T ⊆ Eall := by
      intro e he
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [Eall, SimpleGraph.mem_edgeFinset, h01, h12, h20]
    have hTcard : T.card = 3 := by
      have hne1 : s(v0, v1) ≠ s(v1, v2) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [v0, v1, v2] at h1 h2
      have hne2 : s(v0, v1) ≠ s(v2, v0) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [v0, v1, v2] at h1 h2
      have hne3 : s(v1, v2) ≠ s(v2, v0) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [v0, v1, v2] at h1 h2
      simp [T, hne1, hne2, hne3]
    have hFcard : F.card = (Eall \ T).powerset.card := by
      refine Finset.card_bij (fun G _ => G.edgeFinset \ T) ?_ ?_ ?_
      · intro G _
        rw [Finset.mem_powerset]
        intro e he
        rw [Finset.mem_sdiff] at he ⊢
        refine ⟨?_, he.2⟩
        simp only [Eall, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top, Set.mem_setOf_eq]
        exact SimpleGraph.not_isDiag_of_mem_edgeSet G (SimpleGraph.mem_edgeFinset.mp he.1)
      · intro G1 hG1 G2 hG2 heq
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hG1 hG2
        have hT1 : T ⊆ G1.edgeFinset := by
          intro e he; simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> simp [SimpleGraph.mem_edgeFinset, hG1]
        have hT2 : T ⊆ G2.edgeFinset := by
          intro e he; simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> simp [SimpleGraph.mem_edgeFinset, hG2]
        have heq_all : G1.edgeFinset = G2.edgeFinset := by
          rw [← Finset.sdiff_union_of_subset hT1, ← Finset.sdiff_union_of_subset hT2, heq]
        ext u v
        have := Finset.ext_iff.mp heq_all s(u, v)
        simpa [SimpleGraph.mem_edgeFinset] using this
      · intro S hS
        rw [Finset.mem_powerset] at hS
        let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet ((S ∪ T : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
        have hGedge : G.edgeFinset = S ∪ T := by
          ext e
          simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
            Finset.mem_coe, Finset.mem_union, Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro he
          have heE : e ∈ Eall := by
            rcases he with heS | heT
            · exact (Finset.mem_sdiff.mp (hS heS)).1
            · exact hTsub heT
          simpa [Eall, SimpleGraph.mem_edgeFinset] using heE
        have hGF : G ∈ F := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · have : s(v0, v1) ∈ G.edgeFinset := by rw [hGedge]; simp [T]
            exact SimpleGraph.mem_edgeFinset.mp this
          · have : s(v1, v2) ∈ G.edgeFinset := by rw [hGedge]; simp [T]
            exact SimpleGraph.mem_edgeFinset.mp this
          · have : s(v2, v0) ∈ G.edgeFinset := by rw [hGedge]; simp [T]
            exact SimpleGraph.mem_edgeFinset.mp this
        refine ⟨G, hGF, ?_⟩
        ext e
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, G, SimpleGraph.edgeSet_fromEdgeSet,
          Set.mem_diff, Finset.mem_coe, Finset.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨heST, _⟩, heT⟩
          exact heST.resolve_right heT
        · intro heS
          have heE := (Finset.mem_sdiff.mp (hS heS)).1
          have hnd : ¬ e.IsDiag := by simpa [Eall, SimpleGraph.mem_edgeFinset] using heE
          exact ⟨⟨Or.inl heS, hnd⟩, (Finset.mem_sdiff.mp (hS heS)).2⟩
    rw [hFcard, Finset.card_powerset, Finset.card_sdiff_of_subset hTsub, hEcard, hTcard]
    have h3le : 3 ≤ n.choose 2 := by
      have : (3 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
      simpa using this
    calc 8 * 2 ^ (n.choose 2 - 3) = 2 ^ 3 * 2 ^ (n.choose 2 - 3) := by norm_num
      _ = 2 ^ (3 + (n.choose 2 - 3)) := (pow_add 2 3 _).symm
      _ = 2 ^ (n.choose 2) := by rw [Nat.add_sub_of_le h3le]
end

-- forge:entry x1501_03129_thm1 kind=proved origin=conjecture
section
/- Main theorem (Sec. 2): every K_{p+1}-free graph with e(G) ≥ e(T_{n,p}) - t has a p-partite subgraph H_0 ≤ G with at least e(G) - t edges. -/
theorem x1501_03129_thm1_aux_ind : ∀ (p : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree (p + 1) →
    ∃ c : V → Fin p, open Classical in
      2 * (∑ v : V, G.degree v) ≤ (∑ v : V, (SimpleGraph.comap c ⊤).degree v) + (∑ v : V, (G ⊓ SimpleGraph.comap c ⊤).degree v) := by
  intro p
  induction p with
  | zero =>
    intro V _ _ G _ hfree
    have hempty : IsEmpty V := ⟨fun v => by
      have h1 : G.IsNClique 1 ({v} : Finset V) := ⟨by simp [SimpleGraph.isClique_iff], by simp⟩
      exact hfree {v} h1⟩
    exact ⟨isEmptyElim, by simp⟩
  | succ p ih =>
    intro V _ _ G _ hfree
    classical
    rcases isEmpty_or_nonempty V with hE | hNE
    · exact ⟨isEmptyElim, by simp⟩
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v => G.degree v) Finset.univ_nonempty
    let B : Finset V := G.neighborFinset x
    let A : Finset V := Finset.univ \ B
    have hBmem : ∀ v : V, v ∈ B ↔ G.Adj x v := fun v => SimpleGraph.mem_neighborFinset G x v
    have hAmem : ∀ v : V, v ∈ A ↔ ¬ G.Adj x v := fun v => by simp [A, hBmem]
    have hBcard : B.card = G.degree x := G.card_neighborFinset_eq_degree x
    let GB : SimpleGraph B := G.induce (B : Set V)
    have hGBfree : GB.CliqueFree (p + 1) := by
      intro s hs
      let s' : Finset V := insert x (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hxnot : x ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro y _ hy
        have hyB : y.val ∈ B := y.2
        rw [hy, hBmem] at hyB
        exact G.irrefl hyB
      have hcard' : s'.card = p + 2 := by
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_map, hs.2]
      have hcl' : G.IsClique (s' : Set V) := by
        intro u hu v hv huv
        simp only [s', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hu hv
        rcases hu with rfl | ⟨u', hu', rfl⟩
        · rcases hv with rfl | ⟨v', hv', rfl⟩
          · exact absurd rfl huv
          · exact (hBmem v'.val).mp v'.2
        · rcases hv with rfl | ⟨v', hv', rfl⟩
          · exact ((hBmem u'.val).mp u'.2).symm
          · have hne : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
            exact hs.1 hu' hv' hne
      exact hfree s' ⟨hcl', hcard'⟩
    obtain ⟨cB, hcB⟩ := ih B GB hGBfree
    let c : V → Fin (p + 1) := fun v => if h : v ∈ B then Fin.succ (cB ⟨v, h⟩) else 0
    refine ⟨c, ?_⟩
    have hcA : ∀ u ∈ A, c u = 0 := fun u hu => by
      have : u ∉ B := (Finset.mem_sdiff.mp hu).2
      simp [c, this]
    have hcB_val : ∀ (v : B), c v.val = Fin.succ (cB v) := fun v => by simp [c, v.2]
    have hunion : (Finset.univ : Finset V) = A ∪ B := by
      ext v; simp only [A, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    have hdeg_split : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        ∑ v : V, H.degree v = (∑ u ∈ A, (Finset.univ.filter (fun w => H.Adj u w)).card) +
          (∑ v ∈ B, (Finset.univ.filter (fun w => H.Adj v w)).card) := by
      intro H _
      have hdisj : Disjoint A B := Finset.sdiff_disjoint
      rw [← Finset.sum_union hdisj, ← hunion]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← H.card_neighborFinset_eq_degree v]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    have hpart_cnt : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (u : V),
        (Finset.univ.filter (fun w => H.Adj u w)).card =
          (A.filter (fun w => H.Adj u w)).card + (B.filter (fun w => H.Adj u w)).card := by
      intro H _ u
      have hdisj : Disjoint (A.filter (fun w => H.Adj u w)) (B.filter (fun w => H.Adj u w)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, ← hunion]
    have hsym_AB : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        ∑ u ∈ A, (B.filter (fun v => H.Adj u v)).card = ∑ v ∈ B, (A.filter (fun u => H.Adj v u)).card := by
      intro H _
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : H.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ H.Adj v u := fun hvu => h hvu.symm
        simp [h, h']
    have hG_A : ∑ u ∈ A, (Finset.univ.filter (fun w => G.Adj u w)).card ≤ A.card * B.card := by
      calc ∑ u ∈ A, (Finset.univ.filter (fun w => G.Adj u w)).card
          = ∑ u ∈ A, G.degree u := Finset.sum_congr rfl fun u _ => by
              rw [← G.card_neighborFinset_eq_degree u]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
        _ ≤ ∑ _u ∈ A, G.degree x := Finset.sum_le_sum fun u _ => hx u (Finset.mem_univ u)
        _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul, hBcard]
    have hG_B_eq : ∑ v ∈ B, (B.filter (fun w => G.Adj v w)).card = ∑ v : B, GB.degree v := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← GB.card_neighborFinset_eq_degree v]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter] at hw
        exact (SimpleGraph.mem_neighborFinset GB v ⟨w, hw.1⟩).mpr hw.2
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · intro w hw
        exact ⟨w.val, Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset GB v w).mp hw⟩, Subtype.eta w w.2⟩
    let K : SimpleGraph V := SimpleGraph.comap c ⊤
    have hK_A : ∑ u ∈ A, (Finset.univ.filter (fun w => K.Adj u w)).card = A.card * B.card := by
      calc ∑ u ∈ A, (Finset.univ.filter (fun w => K.Adj u w)).card
          = ∑ u ∈ A, B.card := Finset.sum_congr rfl fun u hu => by
              congr 1; ext w
              simp only [K, SimpleGraph.comap_adj, SimpleGraph.top_adj, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hcA u hu]
              by_cases hw : w ∈ B
              · simp [c, hw, (Fin.succ_ne_zero _).symm]
              · simp [c, hw]
        _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
    have hK_BA : ∑ v ∈ B, (A.filter (fun u => K.Adj v u)).card = A.card * B.card := by
      calc ∑ v ∈ B, (A.filter (fun u => K.Adj v u)).card
          = ∑ _v ∈ B, A.card := Finset.sum_congr rfl fun v hv => by
              congr 1; ext u
              simp only [K, SimpleGraph.comap_adj, SimpleGraph.top_adj, Finset.mem_filter, and_iff_left_iff_imp]
              intro hu
              rw [hcA u hu]
              simp [c, hv]
        _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hK_BB : ∑ v ∈ B, (B.filter (fun w => K.Adj v w)).card = ∑ v : B, (SimpleGraph.comap cB ⊤).degree v := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← (SimpleGraph.comap cB ⊤).card_neighborFinset_eq_degree v]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter] at hw
        have hne : c v.val ≠ c w := hw.2
        rw [hcB_val v, hcB_val ⟨w, hw.1⟩] at hne
        exact (SimpleGraph.mem_neighborFinset _ v ⟨w, hw.1⟩).mpr (fun h => hne (congrArg Fin.succ h))
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · intro w hw
        have hne : cB v ≠ cB w := (SimpleGraph.mem_neighborFinset _ v w).mp hw
        refine ⟨w.val, Finset.mem_filter.mpr ⟨w.2, ?_⟩, Subtype.eta w w.2⟩
        show c v.val ≠ c w.val
        rw [hcB_val v, hcB_val w]
        exact fun h => hne (Fin.succ_injective _ h)
    have hGK_A : ∑ u ∈ A, (Finset.univ.filter (fun w => (G ⊓ K).Adj u w)).card =
        ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card := by
      refine Finset.sum_congr rfl fun u hu => by
        congr 1; ext w
        simp only [K, SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcA u hu]
        by_cases hw : w ∈ B
        · simp [c, hw, (Fin.succ_ne_zero _).symm]
        · simp [c, hw]
    have hGK_BA : ∑ v ∈ B, (A.filter (fun u => (G ⊓ K).Adj v u)).card =
        ∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card := by
      refine Finset.sum_congr rfl fun v hv => by
        congr 1; ext u
        simp only [K, SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj, Finset.mem_filter]
        constructor
        · rintro ⟨hu, hG, _⟩; exact ⟨hu, hG⟩
        · rintro ⟨hu, hG⟩; refine ⟨hu, hG, ?_⟩; rw [hcA u hu]; simp [c, hv]
    have hGK_BB : ∑ v ∈ B, (B.filter (fun w => (G ⊓ K).Adj v w)).card = ∑ v : B, (GB ⊓ SimpleGraph.comap cB ⊤).degree v := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← (GB ⊓ SimpleGraph.comap cB ⊤).card_neighborFinset_eq_degree v]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter] at hw
        have hne : c v.val ≠ c w := hw.2.2
        rw [hcB_val v, hcB_val ⟨w, hw.1⟩] at hne
        exact (SimpleGraph.mem_neighborFinset _ v ⟨w, hw.1⟩).mpr ⟨hw.2.1, fun h => hne (congrArg Fin.succ h)⟩
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · intro w hw
        have ⟨hG, hne⟩ := (SimpleGraph.mem_neighborFinset _ v w).mp hw
        refine ⟨w.val, Finset.mem_filter.mpr ⟨w.2, hG, ?_⟩, Subtype.eta w w.2⟩
        show c v.val ≠ c w.val
        rw [hcB_val v, hcB_val w]
        exact fun h => hne (Fin.succ_injective _ h)
    have hG_tot : ∑ v : V, G.degree v =
        (∑ u ∈ A, (Finset.univ.filter (fun w => G.Adj u w)).card) +
        (∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card) +
        (∑ v : B, GB.degree v) := by
      rw [hdeg_split G]
      have hBsplit : ∑ v ∈ B, (Finset.univ.filter (fun w => G.Adj v w)).card =
          (∑ v ∈ B, (A.filter (fun u => G.Adj v u)).card) + (∑ v ∈ B, (B.filter (fun w => G.Adj v w)).card) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hpart_cnt G v
      rw [hBsplit, ← hsym_AB G, hG_B_eq]
      omega
    have hK_tot : ∑ v : V, K.degree v = 2 * (A.card * B.card) + ∑ v : B, (SimpleGraph.comap cB ⊤).degree v := by
      rw [hdeg_split K, hK_A]
      have hBsplit : ∑ v ∈ B, (Finset.univ.filter (fun w => K.Adj v w)).card =
          (∑ v ∈ B, (A.filter (fun u => K.Adj v u)).card) + (∑ v ∈ B, (B.filter (fun w => K.Adj v w)).card) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hpart_cnt K v
      rw [hBsplit, hK_BA, hK_BB]
      omega
    have hGK_tot : ∑ v : V, (G ⊓ K).degree v =
        2 * (∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card) + ∑ v : B, (GB ⊓ SimpleGraph.comap cB ⊤).degree v := by
      rw [hdeg_split (G ⊓ K), hGK_A]
      have hBsplit : ∑ v ∈ B, (Finset.univ.filter (fun w => (G ⊓ K).Adj v w)).card =
          (∑ v ∈ B, (A.filter (fun u => (G ⊓ K).Adj v u)).card) + (∑ v ∈ B, (B.filter (fun w => (G ⊓ K).Adj v w)).card) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hpart_cnt (G ⊓ K) v
      rw [hBsplit, hGK_BA, ← hsym_AB G, hGK_BB]
      omega
    have hcB' : 2 * (∑ v : B, GB.degree v) ≤ (∑ v : B, (SimpleGraph.comap cB ⊤).degree v) + (∑ v : B, (GB ⊓ SimpleGraph.comap cB ⊤).degree v) := by
      convert hcB
    have hfinal : 2 * (∑ v : V, G.degree v) ≤ (∑ v : V, K.degree v) + (∑ v : V, (G ⊓ K).degree v) := by
      linarith
    convert hfinal

theorem x1501_03129_thm1 (n p t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : G.CliqueFree (p + 1)) (he : x1501_03129_turanEdges n p ≤ G.edgeFinset.card + t) : ∃ (c : Fin n → Fin p) (H0 : SimpleGraph (Fin n)) (_ : DecidableRel H0.Adj), H0 ≤ G ∧ H0 ≤ x1501_03129_completePartite c ∧ G.edgeFinset.card ≤ H0.edgeFinset.card + t := by
  classical
  obtain ⟨c, hc⟩ := x1501_03129_thm1_aux_ind p (Fin n) G hfree
  let H0 : SimpleGraph (Fin n) := G ⊓ x1501_03129_completePartite c
  refine ⟨c, H0, Classical.decRel H0.Adj, inf_le_left, inf_le_right, ?_⟩
  have hGdeg : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hKdeg : ∑ v : Fin n, (x1501_03129_completePartite c).degree v = 2 * (x1501_03129_completePartite c).edgeFinset.card := by
    convert (x1501_03129_completePartite c).sum_degrees_eq_twice_card_edges
  have hHdeg : ∑ v : Fin n, H0.degree v = 2 * H0.edgeFinset.card := by
    convert H0.sum_degrees_eq_twice_card_edges
  have hK_le : (x1501_03129_completePartite c).edgeFinset.card ≤ x1501_03129_turanEdges n p := by
    unfold x1501_03129_turanEdges
    have hle := Finset.le_sup (f := fun c' : Fin n → Fin p => (x1501_03129_completePartite c').edgeFinset.card) (Finset.mem_univ c)
    convert hle
  have hc' : 2 * (∑ v : Fin n, G.degree v) ≤ (∑ v : Fin n, (x1501_03129_completePartite c).degree v) + (∑ v : Fin n, H0.degree v) := by
    convert hc <;> rfl
  have h2 : 2 * G.edgeFinset.card ≤ (x1501_03129_completePartite c).edgeFinset.card + H0.edgeFinset.card := by
    rw [hGdeg, hKdeg, hHdeg] at hc'
    omega
  have hHcard_eq : H0.edgeFinset.card = (@SimpleGraph.edgeFinset _ H0 (@SimpleGraph.fintypeEdgeSet _ H0 _ (Classical.decRel H0.Adj))).card := by
    convert rfl
  omega
end

-- forge:entry x1501_03129_cor2 kind=proved origin=conjecture
section
/- Stability corollary (Sec. 2): edit distance from G to some complete p-partite graph K is at most 3t. -/
theorem x1501_03129_cor2 (n p t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : G.CliqueFree (p + 1)) (he : x1501_03129_turanEdges n p ≤ G.edgeFinset.card + t) : ∃ c : Fin n → Fin p, open Classical in (symmDiff G.edgeFinset (x1501_03129_completePartite c).edgeFinset).card ≤ 3 * t := by
  classical
  obtain ⟨c, H0, instH0, hleG, hleK, hcard⟩ := x1501_03129_thm1 n p t G hfree he
  refine ⟨c, ?_⟩
  let K : SimpleGraph (Fin n) := x1501_03129_completePartite c
  have hK_le : K.edgeFinset.card ≤ x1501_03129_turanEdges n p := by
    unfold x1501_03129_turanEdges
    have hle := Finset.le_sup (f := fun c' : Fin n → Fin p => (x1501_03129_completePartite c').edgeFinset.card) (Finset.mem_univ c)
    convert hle
  have hH_sub_G : H0.edgeFinset ⊆ G.edgeFinset := by
    intro e he; exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hleG (SimpleGraph.mem_edgeFinset.mp he))
  have hH_sub_K : H0.edgeFinset ⊆ K.edgeFinset := by
    intro e he; exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hleK (SimpleGraph.mem_edgeFinset.mp he))
  have hsub_sd : symmDiff G.edgeFinset K.edgeFinset ⊆ (G.edgeFinset \ H0.edgeFinset) ∪ (K.edgeFinset \ H0.edgeFinset) := by
    intro e he
    rw [Finset.mem_symmDiff] at he
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    rcases he with ⟨heG, heK⟩ | ⟨heK, heG⟩
    · left; exact ⟨heG, fun hH => heK (hH_sub_K hH)⟩
    · right; exact ⟨heK, fun hH => heG (hH_sub_G hH)⟩
  have hsd_le : (symmDiff G.edgeFinset K.edgeFinset).card ≤ (G.edgeFinset \ H0.edgeFinset).card + (K.edgeFinset \ H0.edgeFinset).card :=
    (Finset.card_le_card hsub_sd).trans (Finset.card_union_le _ _)
  have h1 : (G.edgeFinset \ H0.edgeFinset).card = G.edgeFinset.card - H0.edgeFinset.card := Finset.card_sdiff_of_subset hH_sub_G
  have h2 : (K.edgeFinset \ H0.edgeFinset).card = K.edgeFinset.card - H0.edgeFinset.card := Finset.card_sdiff_of_subset hH_sub_K
  have hHcard_eq : H0.edgeFinset.card = (@SimpleGraph.edgeFinset _ H0 (@SimpleGraph.fintypeEdgeSet _ H0 _ instH0)).card := by
    convert rfl
  have hHleG : H0.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hH_sub_G
  have hHleK : H0.edgeFinset.card ≤ K.edgeFinset.card := Finset.card_le_card hH_sub_K
  have hsd_eq : (symmDiff G.edgeFinset (x1501_03129_completePartite c).edgeFinset).card = (symmDiff G.edgeFinset K.edgeFinset).card := by
    convert rfl
  omega
end

end Mathlib2
