from math import comb


def passesProfile(counts, targetCard, punctureBounds):
    if counts[7] != 1 or sum(counts) != targetCard:
        return False
    for i in range(8):
        if counts[i] < 0 or counts[i] > comb(7, i):
            return False
    for r in range(7):
        covered = sum(counts[i] * comb(i, r) for i in range(r, min(7, r + 2) + 1))
        if covered < comb(7, r):
            return False
    for j, minCover in punctureBounds:
        lhs = comb(7, j) * minCover
        rhs = sum(counts[i] * comb(i, j) for i in range(j, 8))
        if rhs < lhs:
            return False
    return True


def passesWeight6Overlap(counts):
    # Weight-4 targets containing all a[6] missing coordinates escape every weight-6 word.
    uncovered4 = comb(7 - counts[6], 3)
    return uncovered4 <= 5 * counts[5] + counts[4]


def findProfiles(targetCard):
    punctureBounds = [(1, 8), (2, 5), (3, 3), (4, 2)]
    maxWeights = [comb(7, i) for i in range(7)]
    rawSurvivors = []
    tightSurvivors = []

    def backtrack(weight, remaining, counts):
        if weight == 7:
            if remaining == 0:
                full = tuple(counts + [1])
                if passesProfile(full, targetCard, punctureBounds):
                    rawSurvivors.append(full)
                    if passesWeight6Overlap(full):
                        tightSurvivors.append(full)
            return
        upper = min(remaining, maxWeights[weight])
        for amount in range(upper + 1):
            counts.append(amount)
            backtrack(weight + 1, remaining - amount, counts)
            counts.pop()

    backtrack(0, targetCard - 1, [])
    return rawSurvivors, tightSurvivors


if __name__ == "__main__":
    assert len(findProfiles(12)[0]) == 0
    raw13, tight13 = findProfiles(13)
    assert (0, 0, 2, 1, 3, 5, 1, 1) in raw13
    print(f"M=12 raw survivors: 0 (matches lower7_profile)")
    print(f"M=13 raw survivors (FG030 Theorem 1): {len(raw13)}")
    print(f"M=13 after exact w=6 overlap rule: {len(tight13)}")
    print("Surviving profiles (a0, a1, a2, a3, a4, a5, a6, a7):")
    for profile in tight13:
        print(f"  {profile}")
