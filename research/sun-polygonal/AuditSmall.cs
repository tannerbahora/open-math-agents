// Independently audit the bounded claims for the four open dimensions.
// Compile with csc /optimize+ /out:AuditSmall.exe AuditSmall.cs
// Run AuditSmall.exe 1000000000 for the range reported in README.md.
using System;
using System.Collections.Generic;

public static class AuditSmall
{
    private static int[] Terms(int order, int limit)
    {
        var values = new List<int>();
        long value = 0, increment = 1;
        while (value <= limit)
        {
            values.Add((int)value);
            value += increment;
            increment += order - 2;
        }
        return values.ToArray();
    }

    private static ulong Shifted(ulong[] bits, int word, int shift)
    {
        int index = word - shift / 64;
        if (index < 0) return 0;
        int count = shift % 64;
        return (bits[index] << count) |
            (index > 0 && count > 0 ? bits[index - 1] >> (64 - count) : 0UL);
    }

    private static void Verify(int m, int limit, int maxFirst)
    {
        var first = Terms(m + 1, limit);
        var second = Terms(m + 2, limit);
        var third = Terms(m + 3, limit);
        var pairs = new ulong[limit / 64 + 1];
        foreach (int z in third)
        {
            int remaining = limit - z;
            foreach (int y in second)
            {
                if (y > remaining) break;
                int sum = y + z;
                pairs[sum / 64] |= 1UL << (sum % 64);
            }
        }
        // Keep the exact binary sumset. Apply optional units only when adding
        // the first coordinate. Traverse by first coordinate within each tile.
        const int tileSize = 1024;
        var todo = new int[tileSize];
        var missing = new ulong[tileSize];
        for (int start = 0; start < pairs.Length; start += tileSize)
        {
            int length = Math.Min(tileSize, pairs.Length - start);
            for (int i = 0; i < length; ++i)
            {
                todo[i] = i;
                missing[i] = ulong.MaxValue;
            }
            int usedLast = (limit + 1) % 64;
            if (start + length == pairs.Length && usedLast != 0)
                missing[length - 1] = (1UL << usedLast) - 1UL;
            int count = length;
            for (int x = 0; x <= maxFirst && x < first.Length && count != 0; ++x)
            {
                int next = 0;
                for (int i = 0; i < count; ++i)
                {
                    int pos = todo[i];
                    ulong hits = 0;
                    for (int r = 0; r <= m-3; ++r)
                        hits |= Shifted(pairs, start + pos, first[x] + r);
                    missing[pos] &= ~hits;
                    if (missing[pos] != 0) todo[next++] = pos;
                }
                count = next;
            }
            if (count != 0)
                throw new Exception("An uncovered bit remains in dimension " + m);
        }
        Console.WriteLine("m={0} independently covered 0..{1} using indices x <= {2}", m, limit, maxFirst);
    }

    public static void Main(string[] args)
    {
        if (args.Length != 1) throw new ArgumentException("Supply the verification limit.");
        int limit = int.Parse(args[0]);
        if (limit < 0 || limit > 1000000000) throw new ArgumentOutOfRangeException("limit");
        int[] bounds = {80, 42, 32, 26};
        for (int m = 3; m <= 6; ++m) Verify(m, limit, bounds[m-3]);
    }
}
