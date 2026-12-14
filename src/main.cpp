#include "minones.h"
#include "weighted_state.h"
#include "cert_logger.h"
#include "cli.h"

#include <iostream>
#include <string_view>
#include <unistd.h>

namespace {
void print_help()
{
    std::cout << "Usage: ./maxsat_prover interactive\n"
                 "       ./maxsat_prover generate  # read TARGET DEPTH [INSPECTIONS]\n"
                 "       ./maxsat_prover generate-v2 --profile weighted-compat-v1|weighted-fold-v2|weighted-priority-v2|minones-v2|minones-components-sat-v2|signed-conditions-v2 --target Q [--tau B/A] [--policy FILE] [--out FILE] [--terminal-out FILE] [--unresolved FILE]\n"
                 "Run the interactive search. Type help to list its commands.\n"
                 "Run make check for tests.\n";
}
}

int main(int argc, const char *argv[])
{
    std::string_view command = argc >= 2 ? argv[1] : "--help";
    bool v2 = command == "generate-v2" || command == "_v2-worker";
    if ((argc > 2 && !v2) || command == "help" || command == "--help")
    {
        print_help();
        return argc > 2 ? 1 : 0;
    }
    try
    {
        if (command == "minones-covers") return minones::synthesize(std::cin, std::cout);
        if (command == "priority-effects") return weighted::priority::effects(std::cout);
        if (command == "priority-clean") return weighted::priority::clean_stream(std::cin, std::cout);
        if (command == "interactive")
            return run_interactive(std::cin, std::cout, std::cerr, isatty(STDIN_FILENO));
        if (v2) return weighted::generate_v2(argc, argv);
        if (command == "generate")
            return weighted::generate_certificate(std::cin, std::cout, std::cerr);
        print_help();
        return 1;
    }
    catch (const std::exception &error)
    {
        std::cerr << "ERROR: " << error.what() << '\n';
        return 1;
    }
}
