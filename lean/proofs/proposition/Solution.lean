import Target

open Module Matrix Classical

noncomputable def thSpace {V : Type} [Fintype V]
    (G : SimpleGraph V) (e t : ℝ) :=
  Module.End.eigenspace (toEuclideanLin (spectralMatrix G e)) (2 - e * t)

lemma thDim {V : Type} [Fintype V] (G : SimpleGraph V) (e t : ℝ) :
    eigenMultiplicity G e (2 - e * t) = finrank ℝ (thSpace G e t) := by
  classical
  have h : (spectralMatrix G e).IsHermitian := by
    unfold spectralMatrix
    apply Matrix.IsHermitian.sub
    · exact G.isHermitian_degMatrix ℝ
    · rw [IsHermitian, conjTranspose_smul, star_trivial]
      exact congrArg (e • ·) (G.isHermitian_adjMatrix ℝ).eq
  have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).isFinitelySemisimple
  unfold thSpace eigenMultiplicity
  rw [← hs.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

lemma thRows {V : Type} [Fintype V] (G : SimpleGraph V)
    {e t : ℝ} (he : e = 1 ∨ e = -1)
    (x : EuclideanSpace ℝ V) :
    x ∈ thSpace G e t ↔ ∀ v : V, (∑ w ∈ G.neighborFinset v, x w) =
      (t + e * ((G.degree v : ℝ) - 2)) * x v := by
  classical
  rw [thSpace, Module.End.mem_eigenspace_iff]
  change WithLp.toLp 2 ((spectralMatrix G e).mulVec x.ofLp) = _ ↔ _
  rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
  refine forall_congr' fun v => ?_
  change ((G.degMatrix ℝ - e • G.adjMatrix ℝ).mulVec x.ofLp) v =
    (2 - e * t) * x v ↔ _
  rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    SimpleGraph.degMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply, smul_eq_mul]
  rcases he with rfl | rfl <;> constructor <;> intro h <;> linarith

variable {L : Fin 3 → ℕ} {e t : ℝ}

def thPos (L : Fin 3 → ℕ) (i : Fin 3) : ℕ → ThetaVertex L
  | 0 => .inl 0
  | n + 1 => if h : n < L i - 1 then .inr ⟨i, ⟨n, h⟩⟩ else .inl 1

lemma thLast (hL : ∀ i, 2 ≤ L i) (i : Fin 3) :
    thPos L i (L i) = .inl 1 := by
  have := hL i
  conv => lhs; arg 3; rw [show L i = L i - 1 + 1 by omega]
  simp [thPos]

lemma thInside (i : Fin 3) (j : Fin (L i - 1)) :
    thPos L i (j.val + 1) = .inr ⟨i,j⟩ := by
  simp [thPos, j.isLt]

def thNear (hL : ∀ i, 2 ≤ L i) (b : Fin 2) (i : Fin 3) : ThetaVertex L :=
  .inr ⟨i, ⟨if b = 0 then 0 else L i - 2, by have := hL i; split <;> omega⟩⟩

lemma thNearInj (hL : ∀ i, 2 ≤ L i) (b : Fin 2) :
    Function.Injective (thNear hL b) := by
  intro i j h
  exact congrArg Sigma.fst (Sum.inr.inj h)

open Classical in
lemma thTermSet (hL : ∀ i, 2 ≤ L i) (b : Fin 2) :
    (thetaGraph L).neighborFinset (.inl b) = Finset.univ.image (thNear hL b) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  cases w with
  | inl c =>
    have hn : ¬ ∃ i, L i = 1 := by
      rintro ⟨i, hi⟩
      have := hL i
      omega
    simp [thetaGraph, thNear, hn]
  | inr w =>
    obtain ⟨i,j⟩ := w
    have := hL i
    simp only [thetaGraph, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, Finset.mem_univ]
    constructor
    · intro h
      refine ⟨i, ?_⟩
      unfold thNear
      congr 2
      apply Fin.ext
      dsimp
      split <;> omega
    · rintro ⟨r, h⟩
      have hr : r = i := congrArg Sigma.fst (Sum.inr.inj h)
      subst r
      have hv : (if b = 0 then 0 else L i - 2) = j.val :=
        congrArg (fun y : Σ k, Fin (L k - 1) => y.2.val) (Sum.inr.inj h)
      fin_cases b <;> simp at hv ⊢ <;> omega

lemma thApart (i : Fin 3) (j : Fin (L i - 1)) :
    thPos L i j.val ≠ thPos L i (j.val + 2) := by
  obtain ⟨n,hn⟩ := j
  cases n with
  | zero => simp [thPos]; split <;> simp
  | succ n =>
    have h : n < L i - 1 := by omega
    simp [thPos, h]
    split <;> simp [Fin.ext_iff]
    omega

open Classical in
lemma thIntSet (i : Fin 3) (j : Fin (L i - 1)) :
    (thetaGraph L).neighborFinset (.inr ⟨i,j⟩) =
      {thPos L i j.val, thPos L i (j.val + 2)} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨n,hn⟩ := j
  cases w with
  | inl b =>
    cases n <;> simp [thetaGraph, thPos] <;> split_ifs <;> simp_all <;> omega
  | inr w =>
    obtain ⟨r,k⟩ := w
    by_cases h : i = r
    · subst r
      cases n <;> simp [thetaGraph, thPos] <;>
        split_ifs <;> simp_all <;> simp only [Fin.ext_iff] <;> omega
    · cases n <;> simp [thetaGraph, thPos, h, Ne.symm h] <;>
        split_ifs <;> simp [Ne.symm h]

def thRec (L : Fin 3 → ℕ) (e t : ℝ) (x : ThetaVertex L → ℝ) : Prop :=
  (∑ i, x (thPos L i 1)) = (t + e) * x (.inl 0) ∧
  (∑ i, x (thPos L i (L i - 1))) = (t + e) * x (.inl 1) ∧
  ∀ i n, n < L i - 1 → x (thPos L i (n + 2)) =
    t * x (thPos L i (n + 1)) - x (thPos L i n)

lemma thRecIff (hL : ∀ i, 2 ≤ L i) (he : e = 1 ∨ e = -1)
    (x : EuclideanSpace ℝ (ThetaVertex L)) :
    x ∈ thSpace (thetaGraph L) e t ↔ thRec L e t x.ofLp := by
  classical
  rw [thRows _ he]
  let row := fun v : ThetaVertex L =>
    (∑ w ∈ (thetaGraph L).neighborFinset v, x w) =
      (t + e * (((thetaGraph L).degree v : ℝ) - 2)) * x v
  have ha (b : Fin 2) : row (.inl b) ↔
      (∑ i, x (thNear hL b i)) = (t + e) * x (.inl b) := by
    dsimp [row]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, thTermSet hL,
      Finset.sum_image (thNearInj hL b).injOn, Finset.card_image_of_injective _ (thNearInj hL b)]
    norm_num
  have hb (i : Fin 3) (j : Fin (L i - 1)) : row (.inr ⟨i,j⟩) ↔
      x (thPos L i (j.val + 2)) = t * x (thPos L i (j.val + 1)) - x (thPos L i j.val) := by
    dsimp [row]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, thIntSet, thInside,
      Finset.sum_pair (thApart i j), Finset.card_pair (thApart i j)]
    norm_num
    constructor <;> intro h <;> linarith
  have h₀ (i : Fin 3) : thPos L i 1 = thNear hL 0 i := by
    have : 0 < L i - 1 := by have := hL i; omega
    simp [thPos, this, thNear]
  have h₁ (i : Fin 3) : thPos L i (L i - 1) = thNear hL 1 i := by
    have := hL i
    have h : L i - 2 < L i - 1 := by omega
    rw [show L i - 1 = L i - 2 + 1 by omega]
    simp [thPos, h, thNear]
  unfold thRec
  simp_rw [h₀, h₁]
  constructor
  · intro H
    exact ⟨(ha 0).mp (H _), (ha 1).mp (H _), fun i n hn => (hb i ⟨n,hn⟩).mp (H _)⟩
  · rintro ⟨H₀,H₁,H⟩ (b | ⟨i,j⟩)
    · fin_cases b
      · exact (ha 0).mpr H₀
      · exact (ha 1).mpr H₁
    · exact (hb i j).mpr (H i j.val j.isLt)

-- P n is the paper's p indexed by n - 1.
noncomputable def thP (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * thP t (n + 1) - thP t n

lemma thInv (t : ℝ) (n : ℕ) :
    thP t (n + 1) ^ 2 + thP t n ^ 2 - t * thP t (n + 1) * thP t n = 1 := by
  induction n with
  | zero => norm_num [thP]
  | succ n ih =>
    rw [thP]
    linear_combination ih

noncomputable def thX (t u s : ℝ) (n : ℕ) :=
  thP t n * (s - t * u) + thP t (n + 1) * u

lemma thPstep (t : ℝ) (n : ℕ) : thP t (n + 2) = t * thP t (n + 1) - thP t n := by
  rw [thP]

lemma thStep (t u s : ℝ) (n : ℕ) :
    thX t u s (n + 2) = t * thX t u s (n + 1) - thX t u s n := by
  unfold thX
  rw [thPstep t (n + 1), thPstep t n]
  ring

lemma thArrival (t u s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    thX t u s n = thP t n * s - thP t (n - 1) * u := by
  obtain _ | n := n
  · omega
  unfold thX
  rw [thPstep t n, Nat.add_sub_cancel]
  ring

lemma thBefore (t u s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    thX t u s (n - 1) = thP t (n - 1) * (s - t * u) + thP t n * u := by
  unfold thX
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]

lemma thFirst (t u s : ℝ) : thX t u s 1 = s := by
  simp [thX, thP]

lemma thUnique {x : ThetaVertex L → ℝ} (hx : thRec L e t x) (i : Fin 3)
    (n : ℕ) (hn : n ≤ L i) :
    x (thPos L i n) = thX t (x (.inl 0)) (x (thPos L i 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [thX, thP, thPos]
  | one => rw [thFirst]
  | more n ha hb => rw [hx.2.2 i n (by omega), thStep, ha (by omega), hb (by omega)]

def ThCond (e t : ℝ) (p r : Fin 3 → ℝ) (u v : ℝ) (s : Fin 3 → ℝ) : Prop :=
  (∀ i, v = p i * s i - r i * u) ∧
  (∑ i, s i) = (t + e) * u ∧
  (∑ i, (r i * (s i - t * u) + p i * u)) = (t + e) * v

structure ThData (E : Type) [AddCommGroup E] [Module ℝ E]
    (e t : ℝ) (p r : Fin 3 → ℝ) where
  u : E →ₗ[ℝ] ℝ
  v : E →ₗ[ℝ] ℝ
  s : Fin 3 → E →ₗ[ℝ] ℝ
  cond : ∀ x, ThCond e t p r (u x) (v x) (fun i => s i x)
  uniq : ∀ x, u x = 0 → (∀ i, s i x = 0) → x = 0
  lift : ∀ a b f, ThCond e t p r a b f → ∃ x, u x = a ∧ ∀ i, s i x = f i

noncomputable def thValues (L : Fin 3 → ℕ) (t a b : ℝ) (f : Fin 3 → ℝ) :
    ThetaVertex L → ℝ
  | .inl c => if c = 0 then a else b
  | .inr ⟨i,j⟩ => thX t a (f i) (j.val + 1)

lemma thValuesAt (hL : ∀ i, 2 ≤ L i) {a b : ℝ} {f : Fin 3 → ℝ}
    (h : ThCond e t (fun i => thP t (L i)) (fun i => thP t (L i - 1)) a b f)
    (i : Fin 3) (n : ℕ) (hn : n ≤ L i) :
    thValues L t a b f (thPos L i n) = thX t a (f i) n := by
  cases n with
  | zero => simp [thValues, thPos, thX, thP]
  | succ n =>
    by_cases hi : n < L i - 1
    · simp [thPos, hi, thValues]
    have hn' : n + 1 = L i := by omega
    rw [hn', thLast hL, thArrival _ _ _ (hL i)]
    exact h.1 i

lemma thExist (hL : ∀ i, 2 ≤ L i) {a b : ℝ} {f : Fin 3 → ℝ}
    (h : ThCond e t (fun i => thP t (L i)) (fun i => thP t (L i - 1)) a b f) :
    thRec L e t (thValues L t a b f) := by
  have hx := thValuesAt hL h
  refine ⟨?_, ?_, ?_⟩
  · change _ = (t + e) * a
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.2.1
    rw [hx i 1 (by have := hL i; omega), thFirst]
  · change _ = (t + e) * b
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.2.2
    rw [hx i _ (Nat.sub_le ..), thBefore _ _ _ (hL i)]
  · intro i n hn
    rw [hx i _ (by omega), hx i (n+1) (by omega), hx i n (by omega), thStep]

lemma thNecessary (hL : ∀ i, 2 ≤ L i) {x : ThetaVertex L → ℝ} (hx : thRec L e t x) :
    ThCond e t (fun i => thP t (L i)) (fun i => thP t (L i - 1))
      (x (.inl 0)) (x (.inl 1)) (fun i => x (thPos L i 1)) := by
  refine ⟨fun i => ?_, hx.1, Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hx.2.1⟩
  · have h := thUnique hx i (L i) le_rfl
    rw [thLast hL, thArrival _ _ _ (hL i)] at h
    exact h
  · rw [thUnique hx i (L i - 1) (Nat.sub_le ..), thBefore _ _ _ (hL i)]

noncomputable def thCoord (v : ThetaVertex L) :
    thSpace (thetaGraph L) e t →ₗ[ℝ] ℝ where
  toFun x := x.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def thModel (hL : ∀ i, 2 ≤ L i) (he : e = 1 ∨ e = -1) (t : ℝ) :
    ThData (thSpace (thetaGraph L) e t) e t (fun i => thP t (L i))
      (fun i => thP t (L i - 1)) where
  u := thCoord (.inl 0)
  v := thCoord (.inl 1)
  s i := thCoord (thPos L i 1)
  cond x := thNecessary hL ((thRecIff hL he _).mp x.property)
  uniq := by
    intro x ha hf
    have hx := (thRecIff hL he _).mp x.property
    change x.val (.inl 0) = 0 at ha
    change ∀ i, x.val (thPos L i 1) = 0 at hf
    have hz (i n) (hn : n ≤ L i) : x.val (thPos L i n) = 0 := by
      rw [thUnique hx i n hn, ha, hf]
      simp [thX]
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext w
    change x.val w = 0
    rcases w with b | ⟨i,j⟩
    · fin_cases b
      · exact ha
      · have h := hz 0 (L 0) le_rfl
        rw [thLast hL] at h
        exact h
    · simpa only [thInside] using hz i (j.val + 1) (by omega)
  lift := by
    intro a b f h
    refine ⟨⟨WithLp.toLp 2 (thValues L t a b f), (thRecIff hL he _).mpr (thExist hL h)⟩,
      rfl, fun i => ?_⟩
    change thValues L t a b f (thPos L i 1) = f i
    rw [thValuesAt hL h i 1 (by have := hL i; omega), thFirst]

variable {i j m : Fin 3} {E : Type} [AddCommGroup E] [Module ℝ E]
    {p r : Fin 3 → ℝ}

structure ThTri (i j m : Fin 3) : Prop where
  ij : i ≠ j
  im : i ≠ m
  jm : j ≠ m

lemma ThTri.cover (h : ThTri i j m) (k : Fin 3) : k = i ∨ k = j ∨ k = m := by
  have aux : ∀ i j m k : Fin 3, i ≠ j → i ≠ m → j ≠ m →
      k = i ∨ k = j ∨ k = m := by decide
  exact aux i j m k h.ij h.im h.jm

lemma thThird (h : i ≠ j) : ∃ m, ThTri i j m := by
  have aux : ∀ i j : Fin 3, i ≠ j → ∃ m, i ≠ m ∧ j ≠ m := by decide
  obtain ⟨m, hi, hj⟩ := aux i j h
  exact ⟨m,h,hi,hj⟩

lemma ThTri.sum (h : ThTri i j m) (f : Fin 3 → ℝ) :
    ∑ k, f k = f i + f j + f m := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i,j,m} := by
    ext k
    simp [h.cover k]
  rw [hu, Finset.sum_insert (by simp [h.ij,h.im]), Finset.sum_pair h.jm, add_assoc]

lemma ThTri.assign (h : ThTri i j m) (a b c : ℝ) :
    ∃ f : Fin 3 → ℝ, f i = a ∧ f j = b ∧ f m = c := by
  refine ⟨fun k => if k = i then a else if k = j then b else c, ?_⟩
  simp [Ne.symm h.ij, Ne.symm h.im, Ne.symm h.jm]

lemma thLeOne (a : E →ₗ[ℝ] ℝ) (h : ∀ x, a x = 0 → x = 0) : finrank ℝ E ≤ 1 := by
  have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

lemma thLeTwo (a b : E →ₗ[ℝ] ℝ) (h : ∀ x, a x = 0 → b x = 0 → x = 0) :
    finrank ℝ E ≤ 2 := by
  have hi : Function.Injective (a.prod b) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

variable [FiniteDimensional ℝ E]

lemma thGeOne (a : E →ₗ[ℝ] ℝ) (h : ∀ z, ∃ x, a x = z) : 1 ≤ finrank ℝ E := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := a) h

lemma thGeTwo (a b : E →ₗ[ℝ] ℝ) (h : ∀ z w, ∃ x, a x = z ∧ b x = w) :
    2 ≤ finrank ℝ E := by
  have hs : Function.Surjective (a.prod b) := by
    rintro ⟨z,w⟩
    obtain ⟨x,ha,hb⟩ := h z w
    exact ⟨x, Prod.ext ha hb⟩
  simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective hs

variable (D : ThData E e t p r)

omit [FiniteDimensional ℝ E] in
lemma ThData.left (h : ThTri i j m) (x : E) :
    D.s i x + D.s j x + D.s m x = (t + e) * D.u x := by
  simpa only [h.sum] using (D.cond x).2.1

omit [FiniteDimensional ℝ E] in
lemma ThData.right (h : ThTri i j m) (x : E) :
    (r i * (D.s i x - t * D.u x) + p i * D.u x) +
    (r j * (D.s j x - t * D.u x) + p j * D.u x) +
    (r m * (D.s m x - t * D.u x) + p m * D.u x) = (t + e) * D.v x := by
  simpa only [h.sum] using (D.cond x).2.2

omit [FiniteDimensional ℝ E] in
lemma ThData.zero (h : ThTri i j m) (x : E) (hu : D.u x = 0)
    (hi : D.s i x = 0) (hj : D.s j x = 0) : x = 0 := by
  have hm := D.left h x
  rw [hu, hi, hj] at hm
  apply D.uniq x hu
  intro k
  rcases h.cover k with rfl | rfl | rfl
  · exact hi
  · exact hj
  · linarith

omit [FiniteDimensional ℝ E] in
lemma ThData.reg (x : E) (hu : D.u x = 0) (hv : D.v x = 0) (hi : p i ≠ 0) :
    D.s i x = 0 := by
  have h := (D.cond x).1 i
  rw [hu,hv,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hi

omit [FiniteDimensional ℝ E] in
lemma ThData.sing (hi : p i = 0) (x : E) : D.v x = -(r i) * D.u x := by
  simpa [hi, neg_mul] using (D.cond x).1 i

omit [FiniteDimensional ℝ E] in
include D in
lemma ThData.single (h : ThTri i j m) (hi : p i = 0) (hj : p j ≠ 0) (hm : p m ≠ 0) :
    finrank ℝ E ≤ 1 := by
  apply thLeOne D.u
  intro x hu
  have hv := D.sing hi x
  rw [hu, mul_zero] at hv
  exact D.zero (show ThTri j m i from ⟨h.jm,h.ij.symm,h.im.symm⟩) x hu
    (D.reg x hu hv hj) (D.reg x hu hv hm)

omit [FiniteDimensional ℝ E] in
include D in
lemma ThData.twoBound (h : ThTri i j m) (hi : p i = 0) (hm : p m ≠ 0) :
    finrank ℝ E ≤ 2 := by
  apply thLeTwo D.u (D.s i)
  intro x hu hs
  have hv := D.sing hi x
  rw [hu, mul_zero] at hv
  exact D.zero (show ThTri i m j from ⟨h.im,h.ij,h.jm.symm⟩) x hu hs (D.reg x hu hv hm)

omit [FiniteDimensional ℝ E] in
lemma ThData.diff (h : ThTri i j m) (hi : p i = 0) (hj : p j = 0)
    (hr : r i ≠ r j) (x : E) : D.u x = 0 ∧ D.v x = 0 ∧ (D.s m x = 0 → x = 0) := by
  have hi' := D.sing hi x
  have hj' := D.sing hj x
  have hu : D.u x = 0 := by
    apply (mul_eq_zero.mp (show (r i - r j) * D.u x = 0 by linarith)).resolve_left
    exact sub_ne_zero.mpr hr
  have hv : D.v x = 0 := by rw [hi', hu, mul_zero]
  refine ⟨hu, hv, fun hm => ?_⟩
  have ha := D.left h x
  have hb := D.right h x
  simp only [hu,hv,hm,mul_zero,sub_zero,add_zero] at ha hb
  have hs : D.s i x = 0 := by
    have hh : (r i - r j) * D.s i x = 0 := by linear_combination hb - r j * ha
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hr)
  exact D.zero h x hu hs (by linarith)

include D in
lemma ThData.opposite (h : ThTri i j m) (hi : p i = 0) (hj : p j = 0)
    (hr : r i ≠ r j) (hm : p m ≠ 0) : finrank ℝ E = 0 := by
  apply finrank_eq_zero_iff.mpr
  intro x
  obtain ⟨hu,hv,hz⟩ := D.diff h hi hj hr x
  exact ⟨1, one_ne_zero, by rw [hz (D.reg x hu hv hm), smul_zero]⟩

include D in
lemma ThData.mixed (h : ThTri i j m) (hp : ∀ k, p k = 0)
    (hr : r i ≠ r j) : finrank ℝ E = 1 := by
  apply le_antisymm
  · exact thLeOne (D.s m) fun x => (D.diff h (hp i) (hp j) hr x).2.2
  apply thGeOne (D.s m)
  intro z
  let a := (r j - r m) * z / (r i - r j)
  have ha : (r i - r j) * a = (r j - r m) * z :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr hr)
  obtain ⟨f, fi, fj, fm⟩ := h.assign a (-a-z) z
  have hc : ThCond e t p r 0 0 f := by
    refine ⟨fun k => by simp [hp], ?_, ?_⟩
    · rw [h.sum, fi, fj, fm]; ring
    · rw [h.sum, fi, fj, fm]
      linear_combination ha
  obtain ⟨x, _, hs⟩ := D.lift _ _ _ hc
  exact ⟨x, (hs m).trans fm⟩

include D in
lemma ThData.agree (hp : ∀ k, p k = 0) (hr : ∀ k l, r k = r l)
    (hn : r 0 ≠ 0) (ht : t ≠ 2 * e) : finrank ℝ E = 2 := by
  have h : ThTri 0 1 2 := ⟨by decide, by decide, by decide⟩
  apply le_antisymm
  · apply thLeTwo (D.s 0) (D.s 1)
    intro x hs₀ hs₁
    have ha := D.left h x
    have hb := D.right h x
    rw [hp, hp, hp, hr 1 0, hr 2 0, D.sing (hp 0)] at hb
    have hz : r 0 * ((t - 2 * e) * D.u x) = 0 := by
      linear_combination r 0 * ha - hb
    have hu := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).resolve_left
      (sub_ne_zero.mpr ht)
    exact D.zero h x hu hs₀ hs₁
  apply thGeTwo (D.s 0) (D.s 1)
  intro a b
  obtain ⟨f, f₀, f₁, f₂⟩ := h.assign a b (-a-b)
  have hc : ThCond e t p r 0 0 f := by
    refine ⟨fun k => by simp [hp], ?_, ?_⟩
    · rw [h.sum, f₀, f₁, f₂]; ring
    · rw [h.sum, f₀, f₁, f₂, hr 1 0, hr 2 0]; ring
  obtain ⟨x, _, hs⟩ := D.lift _ _ _ hc
  exact ⟨x, (hs 0).trans f₀, (hs 1).trans f₁⟩

lemma thReverse {P R q u w : ℝ} (hinv : P^2 + R^2 - t*P*R = 1)
    (hq : q^2 = 1) (hp : P ≠ 0) (hw : -q * u = P * w - R * u) :
    R * (w - t * u) + P * u = -q * w := by
  apply mul_left_cancel₀ hp
  linear_combination u * hinv - u * hq - (R + q) * hw

omit [FiniteDimensional ℝ E] in
lemma ThData.balance (h : ThTri i j m) (hi : p i = 0) (hj : p j = 0)
    (hr : r i = r j) (hm : p m ≠ 0) (hq : r i ^ 2 = 1)
    (hinv : p m ^ 2 + r m ^ 2 - t * p m * r m = 1) (x : E) :
    D.s m x = e * D.u x := by
  have hv := D.sing hi x
  have hw := (D.cond x).1 m
  rw [hv] at hw
  have hb := D.right h x
  rw [thReverse hinv hq hm hw, hi, hj, ← hr, hv] at hb
  have hn : 2 * r i ≠ 0 := by
    intro hh
    have hh' : r i = 0 := by linarith
    simp [hh'] at hq
  apply mul_left_cancel₀ hn
  linear_combination r i * D.left h x - hb

lemma thShift {P R q : ℝ} (he : e = 1 ∨ e = -1) (ht : t ≠ 2 * e)
    (hinv : P^2 + R^2 - t*P*R = 1) (hq : q^2 = 1) (hp : P ≠ 0)
    (h : R - q = e * P) : R = 0 ∧ P = -e * q := by
  rw [show q = R - e * P by linarith] at hq
  have hz : (2 * e - t) * P * R = 0 := by
    rcases he with rfl | rfl <;> linear_combination hinv - hq
  have hr := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (sub_ne_zero.mpr ht.symm) hp)
  exact ⟨hr, by rcases he with rfl | rfl <;> linarith⟩

include D in
lemma ThData.fail (h : ThTri i j m) (hi : p i = 0) (hj : p j = 0)
    (hr : r i = r j) (hm : p m ≠ 0) (hq : r i ^ 2 = 1)
    (hinv : p m ^ 2 + r m ^ 2 - t * p m * r m = 1)
    (he : e = 1 ∨ e = -1) (ht : t ≠ 2 * e)
    (hn : ¬ (r m = 0 ∧ p m = -e * r i)) : finrank ℝ E = 1 := by
  apply le_antisymm
  · apply thLeOne (D.s i)
    intro x hs
    have hw := (D.cond x).1 m
    dsimp only at hw
    rw [D.sing hi, D.balance h hi hj hr hm hq hinv] at hw
    have hu : D.u x = 0 := by
      by_contra hu
      apply hn
      apply thShift he ht hinv hq hm
      apply mul_right_cancel₀ hu
      linarith
    have hv : D.v x = 0 := by rw [D.sing hi, hu, mul_zero]
    exact D.zero (show ThTri i m j from ⟨h.im,h.ij,h.jm.symm⟩) x hu hs (D.reg x hu hv hm)
  apply thGeOne (D.s i)
  intro z
  obtain ⟨f, fi, fj, fm⟩ := h.assign z (-z) 0
  have hc : ThCond e t p r 0 0 f := by
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rcases h.cover k with hk | hk | hk
      · simp [hk, hi]
      · simp [hk, hj]
      · simp [hk, fm]
    · rw [h.sum, fi, fj, fm]; ring
    · rw [h.sum, fi, fj, fm, hr]; ring
  obtain ⟨x, _, hs⟩ := D.lift _ _ _ hc
  exact ⟨x, (hs i).trans fi⟩

include D in
lemma ThData.hit (h : ThTri i j m) (hi : p i = 0) (hj : p j = 0)
    (hr : r i = r j) (hm : p m ≠ 0) (he : e = 1 ∨ e = -1)
    (hy : r m = 0 ∧ p m = -e * r i) : finrank ℝ E = 2 := by
  refine le_antisymm (D.twoBound h hi hm) (thGeTwo D.u (D.s i) ?_)
  intro a z
  obtain ⟨f, fi, fj, fm⟩ := h.assign z (t*a-z) (e*a)
  have hc : ThCond e t p r a (-r i * a) f := by
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rcases h.cover k with hk | hk | hk
      · rw [hk, hi]; ring
      · rw [hk, hj, ← hr]; ring
      · rw [hk, hy.1, hy.2, fm]
        rcases he with rfl | rfl <;> ring
    · rw [h.sum, fi, fj, fm]; ring
    · rw [h.sum, fi, fj, fm, hi, hj, ← hr, hy.1, hy.2]; ring
  obtain ⟨x, hu, hs⟩ := D.lift _ _ _ hc
  exact ⟨x, hu, (hs i).trans fi⟩

lemma thExtreme (he : e = 1 ∨ e = -1) (n : ℕ) :
    thP (2 * e) (n + 1) = e ^ n * ((n : ℝ) + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [thP]
  | one => simp [thP]; ring
  | more n ha hb =>
    rw [thPstep _ (n+1), ha, hb, pow_add e n 2, pow_succ e n]
    push_cast
    rcases he with rfl | rfl <;> ring

lemma thAvoid (he : e = 1 ∨ e = -1) {n : ℕ} (hn : 2 ≤ n)
    (hp : thP t n = 0) : t ≠ 2 * e := by
  intro h
  subst t
  obtain _ | n := n
  · omega
  rw [thExtreme he n] at hp
  have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  exact mul_ne_zero (pow_ne_zero _ he') (by positivity) hp

lemma thInvAt (t : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    thP t n ^ 2 + thP t (n-1) ^ 2 - t * thP t n * thP t (n-1) = 1 := by
  have h := thInv t (n-1)
  rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h

include D in
lemma ThData.bound (hn : p 0 = 0 → r 0 ≠ 0) (ht : p 0 = 0 → t ≠ 2 * e) :
    finrank ℝ E ≤ 2 := by
  by_cases hs : ∃ i, p i = 0
  · by_cases ha : ∀ i, p i = 0
    · by_cases hr : ∀ i j, r i = r j
      · exact (D.agree ha hr (hn (ha 0)) (ht (ha 0))).le
      push Not at hr
      obtain ⟨i,j,hd⟩ := hr
      obtain ⟨m,h⟩ := thThird (show i ≠ j from fun heq => hd (congrArg r heq))
      rw [D.mixed h ha hd]
      decide
    push Not at ha
    obtain ⟨i,hi⟩ := hs
    obtain ⟨m,hm⟩ := ha
    obtain ⟨j,h⟩ := thThird (show i ≠ m by rintro rfl; contradiction)
    exact D.twoBound (show ThTri i j m from ⟨h.im,h.ij,h.jm.symm⟩) hi hm
  push Not at hs
  exact thLeTwo D.u D.v fun x hu hv => D.uniq x hu fun k => D.reg x hu hv (hs k)

lemma thAllBound (hL : ∀ i, 2 ≤ L i) (he : e = 1 ∨ e = -1) (t : ℝ) :
    eigenMultiplicity (thetaGraph L) e (2 - e * t) ≤ 2 := by
  rw [thDim]
  apply (thModel hL he t).bound
  · intro hp hr
    have h := thInvAt t (hL 0)
    rw [hp,hr] at h
    norm_num at h
  · exact thAvoid he (hL 0)

lemma thSine (θ : ℝ) (n : ℕ) :
    thP (2 * Real.cos θ) n * Real.sin θ = Real.sin (n * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [thP]
  | one => simp [thP]
  | more n ha hb =>
    rw [thPstep, sub_mul, mul_assoc, ha, hb]
    have aux (x : ℝ) : 2 * Real.cos θ * Real.sin x - Real.sin (x - θ) =
        Real.sin (x + θ) := by
      rw [Real.sin_sub, Real.sin_add]
      ring
    have h := aux (((n + 1 : ℕ) : ℝ) * θ)
    rw [show ((n + 1 : ℕ) : ℝ) * θ - θ = n * θ by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) * θ + θ = ((n + 2 : ℕ) : ℝ) * θ by push_cast; ring] at h
    exact h

variable {k d : ℕ}

noncomputable def thAngle (k d : ℕ) : ℝ := Real.pi * (k : ℝ) / (d : ℝ)

lemma thSinNe (hk : 1 ≤ k) (hd : k < d) : Real.sin (thAngle k d) ≠ 0 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold thAngle
  apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  exact (div_lt_iff₀ hd').mpr (mul_lt_mul_of_pos_left (by exact_mod_cast hd) Real.pi_pos)

lemma thAngleMul (hd : k < d) {n : ℕ} (h : d ∣ n) :
    n * thAngle k d = ((k * (n / d) : ℕ) : ℝ) * Real.pi := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' h
  unfold thAngle
  rw [Nat.cast_mul]
  rw [← mul_div_assoc, div_eq_iff hd']
  linear_combination Real.pi * (k : ℝ) * hn.symm

lemma thDvd (hk : 1 ≤ k) (hd : k < d) (hkd : Nat.Coprime k d) (n : ℕ) :
    thP (2 * Real.cos (thAngle k d)) n = 0 ↔ d ∣ n := by
  constructor
  · intro hp
    have hs := (thSine (thAngle k d) n).symm
    rw [hp, zero_mul] at hs
    obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp hs
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    unfold thAngle at hz
    rw [← mul_div_assoc, eq_div_iff hd'] at hz
    have hc : (n : ℝ) * k = (d : ℝ) * z := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination -hz
    apply hkd.symm.dvd_of_dvd_mul_right
    apply Int.natCast_dvd_natCast.mp
    refine ⟨z, ?_⟩
    exact_mod_cast hc
  · intro hn
    have hs := thSine (thAngle k d) n
    rw [thAngleMul hd hn, Real.sin_nat_mul_pi] at hs
    exact (mul_eq_zero.mp hs).resolve_right (thSinNe hk hd)

lemma thSignAfter (hk : 1 ≤ k) (hd : k < d) {n : ℕ} (hn : d ∣ n) :
    thP (2 * Real.cos (thAngle k d)) (n + 1) = (-1 : ℝ) ^ (k * (n / d)) := by
  apply mul_right_cancel₀ (thSinNe hk hd)
  rw [thSine, Nat.cast_add, Nat.cast_one, add_mul, one_mul, thAngleMul hd hn, add_comm,
    Real.sin_add_nat_mul_pi]

lemma thSignBefore (hk : 1 ≤ k) (hd : k < d) (hkd : Nat.Coprime k d)
    {n : ℕ} (hn : d ∣ n) (hn' : 2 ≤ n) :
    thP (2 * Real.cos (thAngle k d)) (n - 1) = -((-1 : ℝ) ^ (k * (n / d))) := by
  have hs := thPstep (2 * Real.cos (thAngle k d)) (n-1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega,
    thSignAfter hk hd hn, (thDvd hk hd hkd n).mpr hn, mul_zero, zero_sub] at hs
  linarith only [hs]

def ThPair (S : Fin 3 → Prop) (i j m : Fin 3) : Prop :=
  i ≠ j ∧ i ≠ m ∧ j ≠ m ∧ S i ∧ S j ∧ ¬ S m

def ThResult (S : Fin 3 → Prop) (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → Prop)
    (N : ℕ) : Prop :=
  let B := ((∀ i, S i) ∧ (∀ i j, σ i = σ j)) ∨
    (∃ i j m, ThPair S i j m ∧ σ i = σ j ∧ A i m)
  (N = 2 ↔ B) ∧ (¬ B → N ≤ 1) ∧
  ((∀ i, S i) → (∃ i j, σ i ≠ σ j) → N = 1) ∧
  (∀ i j m, ThPair S i j m →
    (σ i ≠ σ j → N = 0) ∧ (σ i = σ j → ¬ A i m → N = 1))

lemma thAssemble {S : Fin 3 → Prop} {σ : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → Prop}
    {N : ℕ} (hne : ∃ i, S i)
    (h₁ : ∀ i j m, ThTri i j m → S i → ¬ S j → ¬ S m → N ≤ 1)
    (h₂ : ∀ i j m, ThPair S i j m →
      (σ i ≠ σ j → N = 0) ∧ (σ i = σ j → ¬ A i m → N = 1) ∧
      (σ i = σ j → A i m → N = 2))
    (h₃ : (∀ i, S i) → (∃ i j, σ i ≠ σ j) → N = 1)
    (h₄ : (∀ i, S i) → (∀ i j, σ i = σ j) → N = 2) :
    ThResult S σ A N := by
  let B := ((∀ i, S i) ∧ (∀ i j, σ i = σ j)) ∨
    (∃ i j m, ThPair S i j m ∧ σ i = σ j ∧ A i m)
  have hlow (hn : ¬ B) : N ≤ 1 := by
    by_cases hall : ∀ i, S i
    · have h : ¬ ∀ i j, σ i = σ j := fun heq => hn (.inl ⟨hall,heq⟩)
      push Not at h
      exact (h₃ hall h).le
    push Not at hall
    obtain ⟨i,hi⟩ := hne
    obtain ⟨m,hm⟩ := hall
    obtain ⟨j,h⟩ := thThird (show i ≠ m by rintro rfl; contradiction)
    by_cases hj : S j
    · have hs : ThPair S i j m := ⟨h.im,h.ij,h.jm.symm,hi,hj,hm⟩
      by_cases heq : σ i = σ j
      · exact ((h₂ i j m hs).2.1 heq (fun ha => hn (.inr ⟨i,j,m,hs,heq,ha⟩))).le
      rw [(h₂ i j m hs).1 heq]
      decide
    exact h₁ i j m ⟨h.im,h.ij,h.jm.symm⟩ hi hj hm
  refine ⟨⟨fun h => ?_, ?_⟩, hlow, h₃, fun i j m h => ⟨(h₂ i j m h).1, (h₂ i j m h).2.1⟩⟩
  · by_contra hn
    have := hlow hn
    omega
  · rintro (⟨ha,hs⟩ | ⟨i,j,m,h,hs,ha⟩)
    · exact h₄ ha hs
    · exact (h₂ i j m h).2.2 hs ha

include D in
lemma ThData.result {S : Fin 3 → Prop} {σ : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → Prop}
    (he : e = 1 ∨ e = -1) (ht : t ≠ 2 * e)
    (hinv : ∀ i, p i ^ 2 + r i ^ 2 - t * p i * r i = 1)
    (hne : ∃ i, S i) (hd : ∀ i, p i = 0 ↔ S i) (hs : ∀ i, S i → r i = -σ i)
    (ha : ∀ i m, S i → (A i m ↔ r m = 0 ∧ p m = -e * r i)) :
    ThResult S σ A (finrank ℝ E) := by
  have hq (i) (hi : S i) : r i ^ 2 = 1 := by
    simpa [(hd i).mpr hi] using hinv i
  have hsign (i j) (hi : S i) (hj : S j) : r i = r j ↔ σ i = σ j := by
    rw [hs i hi, hs j hj, neg_inj]
  refine thAssemble hne ?_ ?_ ?_ ?_
  · intro i j m h hi hj hm
    exact D.single h ((hd i).mpr hi) (mt (hd j).mp hj) (mt (hd m).mp hm)
  · rintro i j m ⟨hij,him,hjm,hi,hj,hm⟩
    have h : ThTri i j m := ⟨hij,him,hjm⟩
    have hpi := (hd i).mpr hi
    have hpj := (hd j).mpr hj
    have hpm := mt (hd m).mp hm
    have hr := hsign i j hi hj
    refine ⟨fun hn => D.opposite h hpi hpj (mt hr.mp hn) hpm, ?_, ?_⟩
    · intro heq hn
      exact D.fail h hpi hpj (hr.mpr heq) hpm (hq i hi) (hinv m) he ht (mt (ha i m hi).mpr hn)
    · intro heq hy
      exact D.hit h hpi hpj (hr.mpr heq) hpm he ((ha i m hi).mp hy)
  · rintro hall ⟨i,j,hij⟩
    obtain ⟨m,h⟩ := thThird (show i ≠ j from fun h => hij (congrArg σ h))
    exact D.mixed h (fun l => (hd l).mpr (hall l)) (mt (hsign i j (hall i) (hall j)).mp hij)
  · intro hall heq
    have hn : r 0 ≠ 0 := by
      intro h
      have hh := hq 0 (hall 0)
      simp [h] at hh
    exact D.agree (fun l => (hd l).mpr (hall l))
      (fun i j => (hsign i j (hall i) (hall j)).mpr (heq i j)) hn ht

lemma thArithmetic (hL : ∀ i, 2 ≤ L i) (hk : 1 ≤ k) (hd : k < d)
    (hkd : Nat.Coprime k d) (e : ℝ) (i m : Fin 3) (hi : d ∣ L i) :
    (d ∣ (L m - 1) ∧ (-1 : ℝ) ^ (k * ((L m - 1) / d)) =
      e * (-1 : ℝ) ^ (k * (L i / d))) ↔
    (thP (2 * Real.cos (thAngle k d)) (L m - 1) = 0 ∧
      thP (2 * Real.cos (thAngle k d)) (L m) =
        -e * thP (2 * Real.cos (thAngle k d)) (L i - 1)) := by
  rw [thDvd hk hd hkd, thSignBefore hk hd hkd hi (hL i), neg_mul_neg]
  apply and_congr_right
  intro hm
  have hs := thSignAfter hk hd hm
  rw [Nat.sub_add_cancel (show 1 ≤ L m by have := hL m; omega)] at hs
  rw [hs]

lemma thAtAngle (hL : ∀ i, 2 ≤ L i) (he : e = 1 ∨ e = -1)
    (hk : 1 ≤ k) (hd : k < d) (hkd : Nat.Coprime k d) (hne : ∃ i, d ∣ L i) :
    ThResult (fun i => d ∣ L i) (fun i => (-1 : ℝ) ^ (k * (L i / d)))
      (fun i m => d ∣ (L m - 1) ∧
        (-1 : ℝ) ^ (k * ((L m - 1) / d)) = e * (-1 : ℝ) ^ (k * (L i / d)))
      (eigenMultiplicity (thetaGraph L) e (2 - e * (2 * Real.cos (thAngle k d)))) := by
  rw [thDim]
  obtain ⟨l, hl⟩ := hne
  apply (thModel hL he (2 * Real.cos (thAngle k d))).result he
  · exact thAvoid he (hL l) ((thDvd hk hd hkd _).mpr hl)
  · exact fun i => thInvAt _ (hL i)
  · exact ⟨l,hl⟩
  · exact fun i => thDvd hk hd hkd (L i)
  · exact fun i hi => thSignBefore hk hd hkd hi (hL i)
  · exact thArithmetic hL hk hd hkd e

theorem wishpool_solution : wishpool_target_prop := by
  intro lengths hL e he
  constructor
  · intro lam
    have h := thAllBound hL he (e * (2 - lam))
    rw [show 2 - e * (e * (2 - lam)) = lam by rcases he with rfl | rfl <;> ring] at h
    exact h
  · intro k d hk hd hkd hne
    exact thAtAngle hL he hk hd hkd hne
