// Compile with csc /optimize+ /out:FirstCrossing.exe FirstCrossing.cs.
// Ordinary polygonal counts are coefficients of three indicator polynomials.
using System;

public class FirstCrossing
{
    // 7 * 2^26 + 1, with primitive root 3. All products use 64-bit arithmetic.
    const int Prime = 469762049;
    const int Limit = 10143892;

    static int Power(int value, int exponent)
    {
        long result = 1, factor = value;
        while (exponent > 0)
        {
            if ((exponent & 1) != 0) result = result * factor % Prime;
            factor = factor * factor % Prime;
            exponent >>= 1;
        }
        return (int)result;
    }

    static void Transform(int[] values, bool inverse)
    {
        int size = values.Length;
        for (int i = 1, j = 0; i < size; i++)
        {
            int bit = size / 2;
            while ((j & bit) != 0) { j ^= bit; bit >>= 1; }
            j ^= bit;
            if (i < j)
            {
                int temporary = values[i];
                values[i] = values[j];
                values[j] = temporary;
            }
        }
        for (int length = 2; length <= size; length *= 2)
        {
            int half = length / 2;
            int root = Power(3, (Prime - 1) / length);
            if (inverse) root = Power(root, Prime - 2);
            var powers = new int[half];
            powers[0] = 1;
            for (int j = 1; j < half; j++)
                powers[j] = (int)((long)powers[j - 1] * root % Prime);
            for (int start = 0; start < size; start += length)
            {
                for (int j = 0; j < half; j++)
                {
                    int left = values[start + j];
                    int right = (int)((long)values[start + j + half] * powers[j] % Prime);
                    int sum = left + right, difference = left - right;
                    values[start + j] = sum >= Prime ? sum - Prime : sum;
                    values[start + j + half] = difference < 0 ? difference + Prime : difference;
                }
            }
        }
        if (inverse)
        {
            int scale = Power(size, Prime - 2);
            for (int i = 0; i < size; i++)
                values[i] = (int)((long)values[i] * scale % Prime);
        }
    }

    public static void Main()
    {
        for (int d = 2; (long)d * d <= Prime; d++)
            if (Prime % d == 0) throw new Exception("The modulus must be prime.");
        if (Power(3, (Prime - 1) / 2) == 1 || Power(3, (Prime - 1) / 7) == 1)
            throw new Exception("The transform needs a primitive root.");
        int size = 1;
        while (size <= 3 * Limit) size *= 2;
        if ((Prime - 1) % size != 0) throw new Exception("Invalid transform length.");

        var product = new int[size];
        for (int i = 0; i < size; i++) product[i] = 1;
        for (int order = 4; order <= 6; order++)
        {
            var term = new int[size];
            for (long x = 0; ; x++)
            {
                long value = (order - 2) * x * (x - 1) / 2 + x;
                if (value > Limit) break;
                term[(int)value] = 1;
            }
            Transform(term, false);
            for (int i = 0; i < size; i++)
                product[i] = (int)((long)product[i] * term[i] % Prime);
        }
        Transform(product, true);

        // For every n <= Limit there are fewer than 3,200^2 choices of (y,z),
        // hence fewer than Prime representations. These coefficients are exact.
        for (int n = 1; n <= Limit; n++)
        {
            int k = product[n];
            if (k > 33 && 10L * n < 9L * k * k)
            {
                if (n != Limit || k != 3363) throw new Exception("Unexpected first crossing.");
                Console.WriteLine("First n with k=a(n)>33 and 10n<9k^2: n={0}, k={1}.", n, k);
                return;
            }
        }
        throw new Exception("The expected crossing was absent.");
    }
}
